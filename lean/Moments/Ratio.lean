module
public import Moments.Interpolation

@[expose] public section
open Finset
namespace Moments
noncomputable section

lemma clear_coeff (P : Finset ℕ) (c : ℕ → ℚ) :
    ∃ (D : ℕ) (z : ℕ → ℤ), 0 < D ∧ ∀ j ∈ P, (z j:ℚ) = D * c j := by
  let D := ∏ j ∈ P, (c j).den
  refine ⟨D, fun j => ((D/(c j).den:ℕ) : ℤ) * (c j).num, prod_pos fun _ _ => Rat.den_pos _, ?_⟩
  intro j hj
  have hd : (c j).den ∣ D := Finset.dvd_prod_of_mem _ hj
  rw [Int.cast_mul,Int.cast_natCast]
  conv_rhs => lhs; rw [← Nat.div_mul_cancel hd, Nat.cast_mul]
  rw [mul_assoc, Rat.den_mul_eq_num]

def perturb (P : Finset ℕ) (z : ℕ → ℤ) (a D : ℕ) : Vec := fun v =>
  (if v = a then (D:ℤ) else 0) +
  ∑ j ∈ P, ((if v = 2*j then z j else 0) - if v = j then z j else 0)

lemma perturb_apply {P : Finset ℕ} {z : ℕ → ℤ} {a u D : ℕ} {c : ℕ → ℚ}
    (ha : a ∈ Icc 1 u) (hs : ∀ j ∈ P, j ∈ Icc 1 u ∧ 2*j ∈ Icc 1 u)
    (hz : ∀ j ∈ P, (z j:ℚ) = D * c j) (f : ℕ → ℚ) :
    (∑ v ∈ Icc 1 u, (perturb P z a D v:ℚ) * f v) =
      D * (f a + ∑ j ∈ P, c j * (f (2*j) - f j)) := by
  simp only [perturb,Int.cast_add,Int.cast_sum,Int.cast_sub, Int.cast_ite, Int.cast_zero,
    Int.cast_natCast,add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,zero_mul,
    Finset.sum_ite_eq',ha,↓reduceIte]
  rw [sum_comm,mul_add,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  obtain ⟨h1,h2⟩ := hs j hj
  simp [sub_mul,ite_mul,Finset.sum_sub_distrib,h1,h2,hz j hj,mul_sub,mul_assoc]

/-- There are enough poles to prescribe any rational derivative per unit mass.
    This statement deliberately makes no estimate on the clearing factor. -/
theorem prescribe_ratio {m u b : ℕ} {P : Finset ℕ} (hb : m < 2^b) (hb' : 2^b ≤ u)
    (hp : ∀ j ∈ P, m < j ∧ 2*j ≤ u) (hc : m+1+(m+1)/2+1 < P.card) (r : ℚ) :
    ∃ w, Admissible u m w ∧ 0 < Q u w ∧ J u w = Q u w * r := by
  let a := 2^b
  have ha : a ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,hb'⟩
  have hs : ∀ j ∈ P, j ∈ Icc 1 u ∧ 2*j ∈ Icc 1 u := by
    intro j hj
    have := hp j hj
    simp only [mem_Icc]; omega
  let g := fun i : ℕ => (1:ℚ)/((a:ℚ)-i)
  obtain ⟨f,hf,_⟩ := prescribe m g (fun _ => 0)
  obtain ⟨c,cs,cv,cj⟩ := interpolate_jet (nodes m) P
    (by simpa using nodes_int (Nat.zero_le m))
    ((Nat.add_le_add_right (nodes_card m) 1).trans_lt hc)
    (fun y hy j hj => nodes_sep (hp j hj).1 y hy) f (-(b:ℚ)) (4/3*(1/(a:ℚ)^2-r))
  obtain ⟨D,z,hD,hz⟩ := clear_coeff P c
  let w := perturb P z a D
  have evalW := perturb_apply ha hs hz
  have hq : Q u w = D := by
    apply Int.cast_injective (α:=ℚ)
    simpa [Q,w] using evalW (fun _ => 1)
  refine ⟨w,⟨?_,?_,?_⟩,by rw [hq]; exact_mod_cast hD,?_⟩
  · intro v _ hv
    have hne : v ≠ a := by omega
    unfold w perturb
    rw [ite_eq_right hne,zero_add]
    apply sum_eq_zero
    intro j hj
    have := hp j hj
    simp [show v ≠ j by omega, show v ≠ 2*j by omega]
  · intro i hi
    have hd : S u i w = (D:ℚ)*(g i + (frac P c ((i:ℚ)/2)/2 - frac P c i)) := by
      have hh := evalW (fun v => 1/((v:ℚ)-i))
      simp only [mul_one_div] at hh
      unfold S w
      rw [hh]
      unfold frac g
      rw [sum_div,← sum_sub_distrib]
      congr 2
      apply sum_congr rfl
      intro j hj
      have h1 : (i:ℚ) < j := by exact_mod_cast (hi.trans_lt (hp j hj).1)
      have h2 : (i:ℚ) < 2*j := by exact_mod_cast (show i < 2*j by have := hp j hj; omega)
      rw [Nat.cast_mul,Nat.cast_ofNat]
      have e : (j:ℚ)-i/2 = (2*j-i)/2 := by ring
      rw [e, div_div_eq_mul_div, mul_sub, mul_one_div, mul_one_div]
      ring
    rw [hd,cv _ (nodes_int hi),cv _ (nodes_half hi),← hf i hi]
    ring
  · intro p _
    unfold L w
    rw [evalW (fun v => (v.factorization p:ℚ))]
    have e : (∑ j ∈ P, c j * (((2*j:ℕ).factorization p:ℚ) - j.factorization p)) =
        (∑ j ∈ P, c j) * ((2:ℕ).factorization p:ℚ) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      have j0 : j ≠ 0 := by have := hp j hj; omega
      rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) j0,add_apply,Nat.cast_add,
        add_sub_cancel_right]
    rw [e,cs,show a = 2^b from rfl,Nat.factorization_pow,smul_apply,smul_eq_mul,Nat.cast_mul]
    ring
  · have hh := evalW (fun v => 1/(v:ℚ)^2)
    simp only [mul_one_div] at hh
    unfold J w
    rw [hh,hq,Int.cast_natCast]
    have e : (∑ j ∈ P, c j * (1/((↑(2*j:ℕ):ℚ)^2) - 1/(j:ℚ)^2)) =
        -3/4 * (∑ j ∈ P, c j / (j:ℚ)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj' : (0:ℚ) < j := by exact_mod_cast (show 0 < j by have := hp j hj; omega)
      push_cast
      field_simp
      ring
    rw [e,cj]
    ring

theorem rational_ratio (n : ℕ) (hn : 3 ≤ n) (r : ℚ) :
    ∃ w, Admissible (32*n) (6*n) w ∧ 0 < Q (32*n) w ∧ J (32*n) w = Q (32*n) w * r := by
  let b := Nat.log 2 (6*n) + 1
  have hb : 6*n < 2^b := Nat.lt_pow_succ_log_self (by decide) _
  have hb' : 2^b ≤ 32*n := by
    unfold b
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : 6*n ≠ 0)
    omega
  apply prescribe_ratio (P:=Icc (6*n+1) (16*n)) hb hb'
  · intro j hj; rw [mem_Icc] at hj; omega
  · rw [Nat.card_Icc]; omega

end
end Moments
