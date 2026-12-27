module
public import Moments.Denominator

@[expose] public section
open Finset
namespace Moments
noncomputable section

def H (t : ℕ) : ℚ := ∑ k ∈ Icc 1 t, 1/(k:ℚ)
def Y (u i : ℕ) (w : Vec) : ℚ := ∑ v ∈ Icc 1 u, (w v : ℚ) * H (v-i-1)

lemma harmonic_step (n : ℕ) : H (n+1) = H n + 1 / ((n+1:ℕ):ℚ) := by
  have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j; simp; omega
  unfold H
  rw [e,sum_insert (by simp),add_comm]

theorem harmonic_shift {u m : ℕ} {w : Vec} (h : Admissible u m w) (i : ℕ) (hi : i ≤ m) :
    Y u 0 w = Y u i w := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [ih (by omega)]
    suffices Y u j w = Y u (j+1) w + S u (j+1) w by
      rwa [h.moments _ hi, add_zero] at this
    unfold Y S
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    by_cases hvm : v ≤ m
    · simp [h.support v hv hvm]
    have e : v-j-1 = (v-(j+1)-1)+1 := by omega
    rw [e,harmonic_step,mul_add,← e,show v-j-1=v-(j+1) by omega,
      Nat.cast_sub (by omega)]
    ring

theorem harmonic_cleared {u m : ℕ} {w : Vec} (h : Admissible u m w) :
    (Y u 0 w).den ∣ (u-m-1).lcmUpto := by
  rw [harmonic_shift h m le_rfl]
  apply den_sum
  intro v hv
  unfold H
  rw [Finset.mul_sum]
  apply den_sum
  intro i hi
  rw [← mul_div_assoc, mul_one]
  apply (den_div _ _).trans
  have : i ∈ Icc 1 (u-m-1) := by
    simp only [mem_Icc] at hv hi ⊢; omega
  exact dvd_lcm (f:=id) this

end
end Moments
