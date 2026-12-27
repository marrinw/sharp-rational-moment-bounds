module
public import Moments.Grid
@[expose] public section

open Finset Polynomial
namespace Moments.Grid
noncomputable section

/-- Each column moves an integer from j+i to twice that index. -/
def swaps (j r : ℕ) (c : ℕ → ℤ) : Vec :=
  fun v => ∑ i ∈ range (r+1),
    ((if 2*(j+i) = v then c i else 0) - if j+i = v then c i else 0)

lemma swaps_support {j m r : ℕ} {c : ℕ → ℤ} (hj : m < j) {v : ℕ} (hv : v ≤ m) :
    swaps j r c v = 0 := by
  apply sum_eq_zero
  intro i _
  simp [show 2*(j+i) ≠ v by omega, show j+i ≠ v by omega]

lemma swaps_apply {j r u : ℕ} (hj : 0 < j) (hu : 2*(j+r) ≤ u)
    (c : ℕ → ℤ) (f : ℕ → ℚ) :
    (∑ v ∈ Icc 1 u, (swaps j r c v:ℚ) * f v) =
      ∑ i ∈ range (r+1), (c i:ℚ) * (f (2*(j+i)) - f (j+i)) := by
  simp only [swaps,Int.cast_sum, Int.cast_sub,Int.cast_ite,Int.cast_zero,
    Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h1 : j+i ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 : 2*(j+i) ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,by omega⟩
  simp [sub_mul,ite_mul,sum_sub_distrib,h1,h2,mul_sub]

lemma swaps_mass {j r u : ℕ} (hj : 0 < j) (hu : 2*(j+r) ≤ u) (c : ℕ → ℤ) :
    Q u (swaps j r c) = 0 := by
  apply Int.cast_injective (α:=ℚ)
  simpa [Q] using swaps_apply hj hu c (fun _ => 1)

lemma swaps_log {j r u : ℕ} (hj : 0 < j) (hu : 2*(j+r) ≤ u)
    (c : ℕ → ℤ) (p : ℕ) :
    L u p (swaps j r c) = (∑ i ∈ range (r+1), (c i:ℚ)) * (2:ℕ).factorization p := by
  unfold L
  rw [swaps_apply hj hu, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.factorization_mul (by decide) (by omega : j+i ≠ 0),add_apply,Nat.cast_add,
    add_sub_cancel_right]

lemma swaps_height {j r u : ℕ} (hj : 0 < j) (hu : 2*(j+r) ≤ u)
    {c : ℕ → ℤ} {M : ℤ} (hc : ∀ i ≤ r, |c i| ≤ M) :
    height u (swaps j r c) ≤ ((r:ℤ)+1)*(2*M) := by
  unfold height swaps
  refine (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine le_trans (b:=∑ _i ∈ range (r+1), 2*M) (sum_le_sum fun i hi => ?_) (by simp)
  rw [mem_range] at hi
  have h1 : j+i ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 : 2*(j+i) ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,by omega⟩
  apply (sum_le_sum fun _ _ => abs_sub _ _).trans
  simp only [apply_ite abs,abs_zero,sum_add_distrib,sum_ite_eq,h1,h2,↓reduceIte]
  linarith [hc i (by omega)]

def poles (j r : ℕ) (c : ℕ → ℤ) (x : ℚ) :=
  ∑ i ∈ range (r+1), (c i:ℚ) / (j+(i:ℚ)-x)

lemma swaps_moment {j r u : ℕ} (hj : 0 < j) (hu : 2*(j+r) ≤ u)
    (c : ℕ → ℤ) (d : ℕ) :
    S u d (swaps j r c) = poles j r c ((d:ℚ)/2)/2 - poles j r c d := by
  unfold S poles
  simp only [div_eq_mul_inv]
  rw [swaps_apply hj hu, Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  have e : (j:ℚ)+i-d*(2:ℚ)⁻¹ = (2*((j:ℚ)+i)-d)*2⁻¹ := by ring
  rw [e,mul_inv_rev,inv_inv]
  ring

lemma swaps_jet {j r u : ℕ} (hj : 0 < j) (hu : 2*(j+r) ≤ u)
    (c : ℕ → ℤ) :
    J u (swaps j r c) = -3/4 * ∑ i ∈ range (r+1), (c i:ℚ) / ((j:ℚ)+i)^2 := by
  unfold J
  simp only [div_eq_mul_inv]
  rw [swaps_apply hj hu,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [mul_pow,mul_inv_rev]
  ring

def seed (m : ℕ) := swaps (m+1) (order m) (coeff m)

lemma seed_poles {m : ℕ} {x : ℚ} (hx : x ≤ m) (hz : (grid m).eval x = 0) :
    poles (m+1) (order m) (coeff m) x = 0 := by
  have h := cauchy (j:=m+1) (by unfold order;omega : 0 < order m)
    (by push_cast;linarith : x < ((m+1:ℕ):ℚ)) (grid_deg m).le
  rw [hz,zero_mul] at h
  simpa only [diff,poles,coeff_eval,Nat.cast_add,Nat.cast_one,mul_div_assoc] using h

theorem seed_ok {m u : ℕ} (hu : 2*(m+1+order m) ≤ u) :
    Admissible u m (seed m) ∧ Q u (seed m) = 0 ∧ height u (seed m) ≤ (2:ℤ)^(5*u) := by
  have hj : 0 < m+1 := by omega
  unfold seed
  refine ⟨⟨fun _ _ hv => swaps_support (Nat.lt_succ_self m) hv,?_,?_⟩,swaps_mass hj hu _,?_⟩
  · intro d hd
    have he : (d:ℚ) ≤ m := by exact_mod_cast hd
    rw [swaps_moment hj hu,seed_poles he (grid_zero hd).1,
      seed_poles (by linarith [Nat.cast_nonneg (α:=ℚ) d] : (d:ℚ)/2 ≤ m) (grid_zero hd).2]
    norm_num
  · intro p _
    have h := annihilate (m+1) (grid_deg m)
    rw [swaps_log hj hu]
    have hz : (∑ i ∈ range (order m+1), (coeff m i:ℚ)) = 0 := by
      simpa only [coeff_eval,diff,Nat.cast_add,Nat.cast_one] using h
    rw [hz,zero_mul]
  · apply (swaps_height hj hu (fun _ hi => coeff_bound hi hu)).trans
    have hr : (order m:ℤ)+1 ≤ 2^u := by
      exact_mod_cast (show order m+1 ≤ 2^u by have := Nat.lt_two_pow_self (n:=u); omega)
    apply (mul_le_mul_of_nonneg_right hr (by positivity : (0:ℤ) ≤ 2*2^(3*u))).trans
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)

lemma jet_kernel {m u : ℕ} (hu : 2*(m+1+order m) ≤ u) :
    J u (seed m) = -3/4 * ((rest m).eval 0 *
      diff (order m) (m+1) (fun x => 1/x)) := by
  have hd : (rest m).natDegree ≤ order m := (rest_deg _).trans (by unfold order;omega)
  have h := cauchy (x:=0) (j:=m+1) (by unfold order;omega : 0 < order m)
    (by positivity) hd
  simp only [sub_zero] at h
  rw [seed, swaps_jet (by omega) hu, ← h]
  congr 1
  unfold diff
  apply sum_congr rfl
  intro i _
  rw [coeff_eval,grid,eval_mul,eval_X]
  push_cast
  have h0 : (m:ℚ)+1+i ≠ 0 := by positivity
  field_simp

def scale (m : ℕ) : ℤ :=
  -2 * ((m:ℤ)+1)^2 * ↑((m+1+order m).choose (order m))

theorem seed_value {m u : ℕ} (hu : 2*(m+1+order m) ≤ u) :
    J u (seed m) * scale m = 3 * (↑(m.choose (m-m/2)):ℚ) := by
  have hr : 0 < order m := by unfold order;omega
  have h := reciprocal (j:=m+1) hr (by omega)
  have hs : (-1:ℚ)^(order m) = (-1)^m * (-1)^(m-m/2) := by
    unfold order
    rw [pow_add,pow_add];norm_num
  rw [hs] at h
  rw [jet_kernel hu, rest_zero,scale]
  push_cast at h ⊢
  have hn : (m:ℚ)+1 ≠ 0 := by positivity
  linear_combination (norm := (field_simp; ring)) 3 * (m.choose (m-m/2):ℚ) * ((m:ℚ)+1) * h

theorem seed_multiple {m u : ℕ} (hu : 2*(m+1+order m) ≤ u) :
    ∃ t : ℤ, J u (seed m) * t = ((3 * (u/3).lcmUpto : ℕ):ℚ) := by
  have hm : m ≤ u/3 := by unfold order at hu;omega
  obtain ⟨b,hb⟩ := (Chebyshev.choose_dvd_lcmUpto (show m-m/2 ≤ m by omega)).trans
    (Nat.lcmUpto_dvd_lcmUpto hm)
  refine ⟨scale m * b,?_⟩
  rw [Int.cast_mul,← mul_assoc,seed_value hu,hb]
  push_cast
  ring


theorem seed_unit {m u p : ℕ} (hu : 2*(m+1+order m) ≤ u)
    (hp : p.Prime) (hl : u < p) :
    Local p (J u (seed m)) ∧ ¬ p ∣ (J u (seed m)).num.natAbs := by
  have hn : ¬ p ∣ u.lcmUpto := fun h =>
    hl.not_ge (Nat.le_of_mem_primesLE (by rw [← Nat.primeFactors_lcmUpto]; exact Nat.mem_primeFactors.mpr ⟨hp,h,Nat.lcmUpto_ne_zero _⟩))
  have hd : Local p (J u (seed m)) :=
    fun h => hn (hp.dvd_of_dvd_pow (h.trans (coarse _ _)))
  refine ⟨hd,?_⟩
  obtain ⟨t,ht⟩ := seed_multiple hu
  have he : (J u (seed m)).num * t =
      ((3 * (u/3).lcmUpto : ℕ):ℤ) * (J u (seed m)).den := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ← Rat.mul_den_eq_num, mul_right_comm,ht]
  intro h
  have hd' : p ∣ (3 * (u/3).lcmUpto) * (J u (seed m)).den := by
    have h1 := dvd_mul_of_dvd_left h t.natAbs
    rw [← Int.natAbs_mul,he,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h1
    exact h1
  have h3 : 3 < p := by unfold order at hu;omega
  rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hd').resolve_right hd) with h0|h0
  · exact Nat.not_dvd_of_pos_of_lt (by decide) h3 h0
  · exact hn (h0.trans (Nat.lcmUpto_dvd_lcmUpto (by omega)))


end
end Moments.Grid
