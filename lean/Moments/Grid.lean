module
public import Moments.Ratio
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section

/-! Finite differences on a consecutive set of poles. -/
open Finset Polynomial
namespace Moments.Grid
noncomputable section

def bin (k : ℕ) : ℚ[X] :=
  C (k.factorial:ℚ)⁻¹ * descPochhammer ℚ k

lemma bin_deg (k : ℕ) : (bin k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ k).le

lemma bin_nat (x k : ℕ) : (bin k).eval (x:ℚ) = x.choose k := by
  rw [bin,eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div,div_eq_inv_mul]

lemma bin_neg (x k : ℕ) :
    (bin k).eval (-(x:ℚ)-1) = (-1)^k * (↑((x+k).choose k):ℚ) := by
  rw [bin,eval_mul,eval_C,descPochhammer_eval_eq_ascPochhammer,
    show -(x:ℚ)-1-k+1 = -((x+k:ℕ):ℚ) by push_cast;ring,
    ascPochhammer_eval_neg_eq_descPochhammer,Nat.cast_choose_eq_descPochhammer_div]
  ring

lemma bin_step (x : ℚ) (k : ℕ) :
    (bin (k+1)).eval x = x * (bin k).eval (x-1) / (k+1:ℚ) := by
  simp only [bin,eval_mul,eval_C,descPochhammer_succ_left,eval_X,eval_comp,
    eval_sub,eval_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [mul_inv_rev,div_eq_mul_inv]
  ring

def weight (r i : ℕ) : ℤ := (-1)^(r-i) * r.choose i

def diff (r j : ℕ) (f : ℚ → ℚ) :=
  ∑ i ∈ range (r+1), (weight r i:ℚ) * f ((j:ℚ)+i)

lemma annihilate {r : ℕ} (j : ℕ) {P : ℚ[X]} (hp : P.natDegree < r) :
    diff r j P.eval = 0 := by
  have e := fwdDiff_iter_eq_sum_shift (1:ℚ) P.eval r (j:ℚ)
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp] at e
  simpa only [Pi.zero_apply, diff, weight, zsmul_eq_mul, nsmul_eq_mul, mul_one] using e.symm

lemma cauchy {r j : ℕ} {x : ℚ} (hr : 0 < r) (hx : x < j)
    {P : ℚ[X]} (hp : P.natDegree ≤ r) :
    diff r j (fun t => P.eval t / (t-x)) =
      P.eval x * diff r j (fun t => 1/(t-x)) := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (P - C (P.eval x)) x by simp [IsRoot])
  have hd : Q.natDegree < r := by
    by_cases h : Q = 0
    · simpa [h] using hr
    have hb := natDegree_sub_le P (C (P.eval x))
    rw [hQ, natDegree_mul (X_sub_C_ne_zero _) h, natDegree_X_sub_C,natDegree_C] at hb
    omega
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (annihilate j hd)
  unfold diff
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e := congrArg (Polynomial.eval ((j:ℚ)+i)) hQ
  simp only [eval_sub, eval_C, eval_mul, eval_X] at e
  have h : (j:ℚ)+i-x ≠ 0 := by linarith [(Nat.cast_nonneg (α:=ℚ) i)]
  field_simp
  linear_combination (weight r i : ℚ) * e

lemma sign_sq (r : ℕ) : (-1:ℚ)^r * (-1)^r = 1 := by
  rw [← mul_pow]; norm_num

lemma reciprocal {r j : ℕ} (hr : 0 < r) (hj : 0 < j) :
    ((-1:ℚ)^r * (↑((j+r).choose r):ℚ)) * diff r j (fun t => 1/t) = 1/(j:ℚ) := by
  let P := (bin r).comp (X-C (j:ℚ)-1)
  have hd : P.natDegree ≤ r := by
    unfold P
    rw [natDegree_comp]
    have h : (X-C (j:ℚ)-1 : ℚ[X]).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      rw [natDegree_X_sub_C,natDegree_one];decide
    exact (Nat.mul_le_mul (bin_deg _) h).trans (by simp)
  have he (x : ℚ) : P.eval x = (bin r).eval (x-j-1) := by simp [P]
  have e := cauchy (x:=0) (j:=j) hr (by exact_mod_cast hj) hd
  simp only [sub_zero,he,zero_sub,bin_neg] at e
  rw [← e,diff,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp only [Nat.cast_zero,add_zero,sub_self,weight,tsub_zero,Nat.choose_zero_right,
      Nat.cast_one,mul_one,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [show (0:ℚ)-1 = -(↑(0:ℕ):ℚ)-1 by simp,bin_neg,Nat.zero_add,Nat.choose_self,
      Nat.cast_one,mul_one,← mul_div_assoc,sign_sq]
  · intro i hi hi0
    rw [add_sub_cancel_left, show (i:ℚ)-1 = ↑(i-1:ℕ) by rw [Nat.cast_sub (by omega)];simp]
    rw [bin_nat,Nat.choose_eq_zero_of_lt (by rw [mem_range] at hi;omega)]
    simp

/-- The nodes 0,1/2,...,m/2 are followed by the remaining integers.
The two blocks give integral binomial values without denominator clearing. -/
def rest (m : ℕ) : ℚ[X] :=
  C (2 / ((m:ℚ)+1)) *
  (bin m).comp (C 2 * X - 1) *
  (bin (m-m/2)).comp (X - C ((m/2:ℕ):ℚ) - 1)

def grid (m : ℕ) := X * rest m
def order (m : ℕ) := m + (m-m/2) + 2

lemma rest_deg (m : ℕ) : (rest m).natDegree ≤ m + (m-m/2) := by
  unfold rest
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_comp]
    have hd : (C 2 * X - 1 : ℚ[X]).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp)
    exact (Nat.mul_le_mul (bin_deg _) hd).trans (by simp)
  · rw [natDegree_comp]
    have hd : (X-C ((m/2:ℕ):ℚ)-1 : ℚ[X]).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      rw [natDegree_X_sub_C,natDegree_one];decide
    exact (Nat.mul_le_mul (bin_deg _) hd).trans (by simp)

lemma grid_deg (m : ℕ) : (grid m).natDegree < order m := by
  unfold grid order
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [natDegree_X]
  have := rest_deg m
  omega

lemma grid_eval (m : ℕ) (x : ℚ) :
    (grid m).eval x = (bin (m+1)).eval (2*x) *
      (bin (m-m/2)).eval (x-↑(m/2:ℕ)-1) := by
  simp only [grid,rest,eval_mul,eval_X,eval_C,eval_comp,eval_sub,eval_one,bin_step]
  ring

lemma grid_nat {m x : ℕ} (hx : m/2 < x) :
    (grid m).eval (x:ℚ) = (↑((2*x).choose (m+1) * (x-m/2-1).choose (m-m/2)):ℚ) := by
  rw [grid_eval,Nat.cast_mul,← bin_nat,← bin_nat]
  rw [Nat.cast_sub (by omega : 1 ≤ x-m/2), Nat.cast_sub hx.le]
  push_cast
  rfl

lemma grid_zero {m i : ℕ} (hi : i ≤ m) :
    (grid m).eval (i:ℚ) = 0 ∧ (grid m).eval ((i:ℚ)/2) = 0 := by
  constructor
  · by_cases h : m/2 < i
    · rw [grid_nat h, Nat.choose_eq_zero_of_lt (show i-m/2-1 < m-m/2 by omega)]
      simp
    rw [grid_eval,show 2*(i:ℚ) = ↑(2*i:ℕ) by push_cast;rfl,bin_nat,
      Nat.choose_eq_zero_of_lt (show 2*i < m+1 by omega)]
    simp
  · rw [grid_eval,mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0),bin_nat,
      Nat.choose_eq_zero_of_lt (show i < m+1 by omega)]
    simp

lemma rest_zero (m : ℕ) :
    (rest m).eval 0 =
      2 / ((m:ℚ)+1) * (-1)^m * ((-1)^(m-m/2) * (↑(m.choose (m-m/2)):ℚ)) := by
  simp only [rest,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_one,mul_zero,zero_sub]
  rw [show -(1:ℚ) = -(↑(0:ℕ):ℚ)-1 by simp,bin_neg,bin_neg,
    Nat.zero_add,Nat.choose_self,Nat.cast_one,mul_one, Nat.add_sub_of_le (show m/2 ≤ m by omega)]
  simp


def coeff (m i : ℕ) : ℤ :=
  let t := m+1+i
  weight (order m) i * ↑((2*t).choose (m+1) * (t-m/2-1).choose (m-m/2))

lemma coeff_eval (m i : ℕ) :
    (coeff m i : ℚ) = (weight (order m) i : ℚ) * (grid m).eval ((m:ℚ)+1+i) := by
  rw [show (m:ℚ)+1+i = ↑(m+1+i:ℕ) by push_cast;rfl,grid_nat (by omega : m/2 < m+1+i)]
  simp only [coeff,Int.cast_mul,Int.cast_natCast]

lemma coeff_bound {m i u : ℕ} (hi : i ≤ order m) (hu : 2*(m+1+order m) ≤ u) :
    |coeff m i| ≤ (2:ℤ)^(3*u) := by
  let t := m+1+i
  have h1 := Nat.choose_le_two_pow (order m) i
  have h2 := Nat.choose_le_two_pow (2*t) (m+1)
  have h3 := Nat.choose_le_two_pow (t-m/2-1) (m-m/2)
  have ht : (order m).choose i * ((2*t).choose (m+1) * (t-m/2-1).choose (m-m/2)) ≤
      2^(3*u) := by
    apply (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)).trans
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by decide) (by unfold t;omega)
  simp only [coeff,weight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast]
  exact_mod_cast ht


end
end Moments.Grid
