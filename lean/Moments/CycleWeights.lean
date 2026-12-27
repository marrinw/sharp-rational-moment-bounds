module
public import Moments.Cycles
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.ZMod.Basic
@[expose] public section
open Finset Polynomial Lagrange
namespace Moments.Cycles
noncomputable section

lemma cancel_reciprocals {F : Type*} [Field F] {α : Type*} [DecidableEq α]
    {s : Finset ℕ} {v : ℕ → F} (hv : Set.InjOn v ↑s)
    (t : Finset α) (x : α → F) (hc : s.card = t.card+1)
    (hsep : ∀ i ∈ s, ∀ a ∈ t, v i ≠ x a) :
    ∃ β : ℕ → F, (∑ i ∈ s, β i) = 1 ∧
      ∀ a ∈ t, (∑ i ∈ s, β i / (v i - x a)) = 0 := by
  let P := nodal t x
  have hg : P.degree < s.card := by rw [hc,degree_nodal];norm_cast;omega
  refine ⟨fun i => P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j),?_,?_⟩
  · rw [← coeff_eq_sum hv hg,hc,Nat.add_sub_cancel,← natDegree_nodal (v:=x)]
    exact (nodal_monic (s:=t) (v:=x)).coeff_natDegree
  intro a ha
  let Q := nodal (t.erase a) x
  have hlt : Q.natDegree < s.card-1 := by
    rw [hc,natDegree_nodal,Nat.add_sub_cancel]
    exact card_erase_lt_of_mem ha
  have hQ : Q.degree < s.card := degree_le_natDegree.trans_lt (by norm_cast;omega)
  rw [← coeff_eq_zero_of_natDegree_lt hlt,coeff_eq_sum hv hQ]
  have he : P = (X-C (x a))*Q := (mul_prod_erase t (fun b => X-C (x b)) ha).symm
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [he,eval_mul,eval_sub,eval_X,eval_C,mul_div_assoc,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hsep i hi a ha))]

lemma integer_weights {p : ℕ} [Fact p.Prime] {s : Finset ℕ}
    (hs : 1 ∈ s) (hc : s.card ≤ p) {β : ℕ → ZMod p} (hβ : (∑ i ∈ s, β i) = 1) :
    ∃ z : ℕ → ℤ, (∑ i ∈ s, z i) = 1 ∧ ∀ i ∈ s,
      (z i:ZMod p) = β i ∧ |z i| ≤ 1 + (p:ℤ)^2 := by
  let b := fun i => ((β i).val:ℤ)
  let A := ∑ i ∈ s.erase 1, b i
  have hb (i : ℕ) : (b i:ZMod p) = β i := by simp [b]
  have ht (i : ℕ) : 0 ≤ b i ∧ b i ≤ p :=
    ⟨by unfold b;positivity,by unfold b;exact_mod_cast (β i).val_lt.le⟩
  let z := fun i => if i = 1 then 1-A else b i
  have hz (i : ℕ) (hi : i ∈ s.erase 1) : z i = b i := ite_eq_right (mem_erase.mp hi).1
  refine ⟨z,?_,fun i _ => ?_⟩
  · rw [← add_sum_erase s _ hs,sum_congr rfl hz]
    simp [z,A]
  by_cases h : i = 1
  · subst i
    have h1 : 0 ≤ A := sum_nonneg fun i _ => (ht i).1
    have h2 : A ≤ (p:ℤ)^2 := by
      apply (sum_le_sum (s:=s.erase 1) (fun i _ => (ht i).2)).trans
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_erase_le).trans hc) (by positivity)
    simp only [z,↓reduceIte]
    constructor
    · unfold A
      rw [Int.cast_sub,Int.cast_one,Int.cast_sum,sum_congr rfl (fun i _ => hb i)]
      rw [← add_sum_erase s _ hs] at hβ
      exact sub_eq_of_eq_add hβ.symm
    exact abs_le.mpr ⟨by omega,by omega⟩
  rw [show z i = b i from ite_eq_right h]
  exact ⟨hb i,by rw [abs_of_nonneg (ht i).1];nlinarith [(ht i).2]⟩

def shifts (m p : ℕ) := Icc 1 (3*(trapped m p).card+1)

theorem cycle_weights {m p : ℕ} [Fact p.Prime] (hp : 3 < p) (hr : Room m p) :
    ∃ z : ℕ → ℤ, (∑ d ∈ shifts m p, z d) = 1 ∧
      (∀ d ∈ shifts m p, |z d| ≤ 1+(p:ℤ)^2) ∧
      ∀ i ∈ trapped m p, ∀ j ∈ Icc (1:ℕ) 3,
        (∑ d ∈ shifts m p, (z d:ZMod p) / (↑i + ↑j * ↑d)) = 0 := by
  classical
  let T := trapped m p ×ˢ Icc 1 3
  let v := fun d : ℕ => (d:ZMod p)
  let x := fun a : ℕ × ℕ => -(a.1:ZMod p) / a.2
  unfold Room at hr
  have hs (d : ℕ) (hd : d ∈ shifts m p) : d < p := by
    have := (mem_Icc.mp hd).2;omega
  have hv : Set.InjOn v ↑(shifts m p) := by
    intro a ha b hb he
    exact (ZMod.val_natCast_of_lt (hs _ ha)).symm.trans
      ((congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt (hs _ hb)))
  have hc : (shifts m p).card = T.card+1 := by
    simp [shifts,T,card_product,Nat.card_Icc];omega
  have hj (j : ℕ) (hj : j ∈ Icc 1 3) : (j:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    rw [mem_Icc] at hj
    exact Nat.not_dvd_of_pos_of_lt hj.1 (by omega)
  have hsep (d : ℕ) (hd : d ∈ shifts m p) (a : ℕ × ℕ) (ha : a ∈ T) :
      v d ≠ x a := by
    obtain ⟨hi,hj'⟩ := mem_product.mp ha
    have hi' := mem_Icc.mp (mem_filter.mp hi).1
    have hd' := mem_Icc.mp hd
    have h3 := mem_Icc.mp hj'
    have hle := Nat.mul_le_mul_right d h3.2
    have he : (↑(a.1 + a.2*d:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    intro h
    have h' := (eq_div_iff (hj _ hj')).mp h
    unfold v at h'
    apply he
    push_cast
    rw [mul_comm,h',add_neg_cancel]
  obtain ⟨β,hβ,hzero⟩ := cancel_reciprocals hv T x hc hsep
  obtain ⟨z,hz,hcast⟩ := integer_weights
    (show 1 ∈ shifts m p from mem_Icc.mpr ⟨le_rfl,by omega⟩)
    (by unfold shifts;rw [Nat.card_Icc];omega) hβ
  refine ⟨z,hz,fun i hi => (hcast i hi).2,fun i hi j hj' => ?_⟩
  have hh := hzero (i,j) (mem_product.mpr ⟨hi,hj'⟩)
  rw [← zero_div (j:ZMod p),← hh,sum_div]
  apply sum_congr rfl
  intro d hd
  have hj0 := hj _ hj'
  rw [(hcast d hd).1,div_div]
  unfold x v
  dsimp
  rw [sub_mul,div_mul_cancel₀ _ hj0]
  ring

end
end Moments.Cycles
