module
public import Moments.UnitRows
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section

open Finset
namespace Moments.Exceptional
noncomputable section

abbrev Rows (m p : ℕ) := Fin (m+1) → ZMod p
variable {m u n p : ℕ} [Fact p.Prime]

/-- Bounded integer columns, already adjusted to have zero logarithm. -/
def columns (u m p : ℕ) [Fact p.Prime] : Set (Rows m p) :=
  {v | ∃ y, UnitPart u m p 0 8 y ∧ ∀ i : Fin (m+1), Red (row u p i y) (v i)}

def Full (u m p : ℕ) [Fact p.Prime] : Prop :=
  ∀ l : Rows m p →ₗ[ZMod p] ZMod p, (∀ v ∈ columns u m p, l v = 0) → l = 0

lemma spans (h : Full u m p) : Submodule.span (ZMod p) (columns u m p) = ⊤ := by
  by_contra hn
  obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  exact hl (h l (fun _ hv => LinearMap.mem_ker.mp (hk (Submodule.subset_span hv))))

lemma realize_sum {b : ℤ} {w : Vec} {g : Rows m p}
    (hw : UnitPart u m p b 200 w) (hg : ∀ i : Fin (m+1), Red (row u p i w) (g i))
    {ι : Type*} (s : Finset ι) (v : ι → Rows m p) (c : ι → ZMod p)
    (hv : ∀ j, v j ∈ columns u m p) :
    ∃ y, UnitPart u m p b (200+(s.card:ℤ)*(p*8)) y ∧
      ∀ i : Fin (m+1), Red (row u p i y) ((g + ∑ j ∈ s, c j • v j) i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w,by simpa using hw,by simpa using hg⟩
  | @insert a s ha ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨z,hz,hr⟩ := hv a
    have ht := hx.join_zero (r:=(c a).val) hz
    refine ⟨_,{ ht with bound := ht.bound.trans ?_ },fun i => ?_⟩
    · rw [card_insert_of_notMem ha]
      push_cast
      have hle : ((c a).val:ℤ) ≤ p := by exact_mod_cast (c a).val_lt.le
      linarith
    rw [row_join,sum_insert ha,add_comm (c a • v a),← add_assoc,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul]
    exact (he i).add ((show Red ((c a).val:ℚ) (c a) by
      simpa using Cycles.nat_red (p:=p) (c a).val).mul (hr i))

theorem span_of_full (hn : 3 ≤ n) (hp : p.Prime) (hl : 315 < p) (hu : 32*n < p^2)
    (hr : six (6*n/p) (32*n/p)) (h : Full (32*n) (6*n) p) :
    Span (32*n) (6*n) p := by
  classical
  intro b hb g
  obtain ⟨w,hw⟩ := log_copy hn hp hl hr hb
  let f : Rows (6*n) p := fun i =>
    ((row (32*n) p i w).num:ZMod p) / ((row (32*n) p i w).den:ZMod p)
  have hf (i : Fin (6*n+1)) : Red (row (32*n) p i w) (f i) :=
    Cycles.reduce (hw.local_row hp hu (Nat.le_of_lt_succ i.isLt))
  obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent (ZMod p) (columns (32*n) (6*n) p)
  have htop : ⊤ ≤ Submodule.span (ZMod p) (Set.range (Subtype.val : s → Rows (6*n) p)) := by
    simp [hspan,spans h]
  let B := Module.Basis.mk hi htop
  let G : Rows (6*n) p := fun i => g i
  let : Fintype s := Fintype.ofFinite _
  have hmem (j : s) : B j ∈ columns (32*n) (6*n) p := by
    rw [show B j = j.val from Module.Basis.mk_apply hi htop j]
    exact hs j.property
  obtain ⟨y,hy,he⟩ := realize_sum hw hf univ B (fun j => B.repr (G-f) j) hmem
  rw [B.sum_repr,add_sub_cancel] at he
  refine ⟨y,{hy with bound := hy.bound.trans ?_},fun i hii => he ⟨i,by omega⟩⟩
  have hc := hi.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at hc
  have hle : 6*n < 3*p := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).mp
    unfold six at hr;omega
  have hcp : ((univ : Finset s).card:ℤ) ≤ 3*(p:ℤ) := by
    rw [card_univ];exact_mod_cast (hc.trans (show 6*n+1 ≤ 3*p by omega))
  have hp' : (315:ℤ) < p := by exact_mod_cast hl
  calc
    _ ≤ 200+3*(p:ℤ)*(p*8) := by gcongr
    _ ≤ 25*(p:ℤ)^2 := by nlinarith
    _ ≤ (p:ℤ)^2*(p:ℤ)^2 := by gcongr;nlinarith
    _ = _ := by ring

end
end Moments.Exceptional

namespace Moments
open Filter Topology Real Exceptional

/-- The last hypothesis is a finite-field linear independence statement
    for the six ranges. No size estimates or integral lifts are assumed. -/
def fullInput (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 315 < p → p ≤ 6*n → 32*n < p^2 →
    six (6*n/p) (32*n/p) → Full (32*n) (6*n) p

theorem sharp_from_full (h : ∀ᶠ n : ℕ in atTop, fullInput n) :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp (406 * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  apply sharp_from_rank
  filter_upwards [eventually_ge_atTop 3,h] with n hn he
  intro p inst hl hm hu hr
  exact span_of_full hn inst.out hl hu hr (he p hl hm hu hr)

end Moments
