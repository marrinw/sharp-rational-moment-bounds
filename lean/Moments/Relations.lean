module
public import Moments.Dual
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section

structure Good (u m p v : ℕ) : Prop where
  low : m < v
  high : v ≤ u
  unit : ¬ p ∣ v

def atom (v : ℕ) : Vec := fun i => if i=v then 1 else 0

variable {u m p a b c d : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma Good.mem (h : Good u m p a) : a ∈ Icc 1 u :=
  mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h.low,h.high⟩

def rect (a b c d : ℕ) : Vec := fun i => atom a i - atom b i - (atom c i - atom d i)

omit [Fact p.Prime] in
lemma rect_ok (ha : Good u m p a) (hb : Good u m p b) (hc : Good u m p c)
    (hd : Good u m p d) (he : a*d=c*b) : UnitPart u m p 0 8 (rect a b c d) := by
  constructor
  · intro v _ hv
    have h (j : ℕ) (hj : Good u m p j) : atom j v = 0 := ite_eq_right ((hv.trans_lt hj.low).ne)
    simp [rect,h _ ha,h _ hb,h _ hc,h _ hd]
  · intro v hv
    have h (j : ℕ) (hj : Good u m p j) : atom j v = 0 :=
      ite_eq_right (by rintro rfl;exact hj.unit hv)
    simp [rect,h _ ha,h _ hb,h _ hc,h _ hd]
  · simp only [Q,rect,atom,sum_sub_distrib,sum_ite_eq',ha.mem,hb.mem,hc.mem,hd.mem,↓reduceIte]
    norm_num
  · intro q _
    have hne (v : ℕ) (h : Good u m p v) : v ≠ 0 := (Nat.zero_le _ |>.trans_lt h.low).ne'
    have hf := congrArg (fun j : ℕ => j.factorization q) he
    rw [Nat.factorization_mul (hne a ha) (hne d hd),Nat.factorization_mul (hne c hc) (hne b hb),
      add_apply,add_apply] at hf
    have hr : (a.factorization q:ℚ)+d.factorization q = (c.factorization q:ℚ)+b.factorization q := by
      exact_mod_cast hf
    simp only [L,rect,atom,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,
      sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq',ha.mem,hb.mem,hc.mem,
      hd.mem,↓reduceIte]
    linarith
  · unfold height rect atom
    apply (sum_le_sum fun _ _ => (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))).trans
    norm_num [apply_ite abs,sum_add_distrib,ha.mem,hb.mem,hc.mem,hd.mem]

def residue (p : ℕ) [Fact p.Prime] (x : ℚ) : ZMod p := x.num / (x.den:ZMod p)

def vector (m p : ℕ) [Fact p.Prime] (v : ℕ) : Rows m p :=
  fun i => residue p (entry p i v)

lemma vector_red (hp : p.Prime) (hu : u < p^2) (ha : Good u m p a) (i : Fin (m+1)) :
    Red (entry p i a) (vector m p a i) :=
  Cycles.reduce (entry_local hp hu ha.high ((Nat.le_of_lt_succ i.isLt).trans_lt ha.low) ha.unit)

lemma rect_mem (hp : p.Prime) (hu : u < p^2) (ha : Good u m p a) (hb : Good u m p b)
    (hc : Good u m p c) (hd : Good u m p d) (he : a*d=c*b) :
    vector m p a - vector m p b - (vector m p c - vector m p d) ∈ columns u m p := by
  have h := rect_ok ha hb hc hd he
  refine ⟨_,h,fun i => ?_⟩
  rw [row_sum hp h.away]
  simp only [rect,atom,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,
    ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq',ha.mem,hb.mem,hc.mem,hd.mem,↓reduceIte,
    Pi.sub_apply]
  exact ((vector_red hp hu ha i).sub (vector_red hp hu hb i)).sub
    ((vector_red hp hu hc i).sub (vector_red hp hu hd i))

def Relation (u m p : ℕ) [Fact p.Prime] (φ : ℕ → ZMod p) : Prop :=
  ∀ a b c d, Good u m p a → Good u m p b → Good u m p c → Good u m p d →
    a*d = c*b → φ a - φ b = φ c - φ d

theorem relation (hp : p.Prime) (hu : u < p^2) {l : Rows m p →ₗ[ZMod p] ZMod p}
    (hl : ∀ v ∈ columns u m p, l v = 0) : Relation u m p (fun t => l (vector m p t)) := by
  intro a b c d ha hb hc hd he
  have h := hl _ (rect_mem hp hu ha hb hc hd he)
  rw [map_sub,map_sub,map_sub,sub_eq_zero] at h
  exact h

end
end Moments.Exceptional
