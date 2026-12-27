module
public import Moments.MiddleStart
@[expose] public section
open Finset
namespace Moments.Cycles
noncomputable section

def half (p i : ℕ) := if i%2 = 0 then i/2 else (i+p)/2
def turn (p i : ℕ) := if i%2 = 0 then 0 else p

lemma half_spec {p i : ℕ} (hp : p.Prime) (h2 : 2 < p) (hi : 0 < i) (hu : i < p) :
    0 < half p i ∧ half p i < p ∧ 2*half p i = i + turn p i ∧ (2*half p i)%p = i := by
  have ho := hp.eq_two_or_odd.resolve_left h2.ne'
  unfold half turn
  split
  · rw [show 2*(i/2) = i by omega,Nat.mod_eq_of_lt hu];omega
  · rw [show 2*((i+p)/2) = i+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hu];omega

def stays (m p : ℕ) : Set ℕ := {i | ∀ k : ℕ, (half p)^[k] i ∈ Icc 1 m}

lemma stays_step {m p i : ℕ} (h : i ∈ stays m p) : half p i ∈ stays m p :=
  fun k => h (k+1)

lemma stays_first {m p i : ℕ} (h : i ∈ stays m p) : i ∈ Icc 1 m := h 0

lemma stays_trapped {m p i : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : m < p)
    (hi : i ∈ stays m p) : i ∈ trapped m p := by
  classical
  have hf : (stays m p).Finite := (Icc 1 m).finite_toSet.subset fun _ h => stays_first h
  have ht (j : ℕ) (hj : j ∈ stays m p) : (2*half p j)%p = j := by
    have hh := mem_Icc.mp (stays_first hj)
    exact (half_spec hp h2 hh.1 (hh.2.trans_lt hm)).2.2.2
  have hin : Set.InjOn (half p) (stays m p) := by
    intro a ha b hb he
    exact (ht a ha).symm.trans (by rw [he,ht b hb])
  have hsur := ((hf.injOn_iff_bijOn_of_mapsTo (fun _ h => stays_step h)).mp hin).2.2
  refine mem_filter.mpr ⟨stays_first hi,fun k => stays_first (p:=p) ?_⟩
  induction k with
  | zero =>
    have h := (mem_Icc.mp (stays_first hi)).2.trans_lt hm
    rwa [pow_zero,one_mul,Nat.mod_eq_of_lt h]
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := hsur ih
    rw [pow_succ',mul_assoc,← Nat.mul_mod_mod,← he,ht a ha]
    exact ha

variable {F : Type*} [Field F]

def back (p : ℕ) (g r : ℕ → F) : ℕ → ℕ → F
  | 0, _ => 0
  | k+1, i => g i + r i * back p g r k (half p i)

theorem solve_paths {m p : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : m < p)
    (g r : ℕ → F) (hg : ∀ i ∈ trapped m p, g i = 0) :
    ∃ a : ℕ → F, (∀ i, i ∉ Icc 1 m → a i = 0) ∧
      ∀ i ∈ Icc 1 m, a i - r i * a (half p i) = g i := by
  classical
  let exits := fun i => ∃ k : ℕ, (half p)^[k] i ∉ Icc 1 m
  let a := fun i => if h : exits i then back p g r (Nat.find h) i else 0
  refine ⟨a,?_,?_⟩
  · intro i hi
    have e : exits i := ⟨0,hi⟩
    have he : Nat.find e = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' e (m:=0) hi)
    unfold a
    rw [dite_eq_left e,he,back]
  intro i hi
  by_cases h : exits i
  · have hn : Nat.find h ≠ 0 := by
      intro hz
      have hh := Nat.find_spec h
      rw [hz,Function.iterate_zero_apply] at hh
      contradiction
    have he : (half p)^[Nat.find h-1] (half p i) ∉ Icc 1 m := by
      rw [← Function.iterate_succ_apply,show (Nat.find h-1).succ = Nat.find h by omega]
      exact Nat.find_spec h
    have h' : exits (half p i) := ⟨_,he⟩
    have hle := Nat.find_min' h' he
    have hge := Nat.find_min' h (m:=Nat.find h'+1) (Nat.find_spec h')
    have heq : Nat.find h = Nat.find h' + 1 := by omega
    simp only [a,dite_eq_left h,dite_eq_left h',heq,back,add_sub_cancel_right]
  · have hs : i ∈ stays m p := fun k => Classical.byContradiction fun e => h ⟨k,e⟩
    have h' : ¬exits (half p i) := by
      rintro ⟨k,hk⟩
      exact hk (stays_step hs k)
    simp [a,h,h',hg i (stays_trapped hp h2 hm hs)]

end
end Moments.Cycles
