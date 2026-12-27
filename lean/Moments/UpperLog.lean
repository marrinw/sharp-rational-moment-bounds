module
public import Moments.Sharp
public import Moments.Logarithms

@[expose] public section
namespace Moments
open Filter Topology Real Finset

/-- Equation (3) with a single error sequence tending to zero. The same
weights work simultaneously for all smaller moment cutoffs. -/
theorem upper_logarithmic :
    ∃ (w : ℕ → Vec) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (∀ m ≤ 6*n, (∀ v ∈ Icc 1 (32*n), v ≤ m → w n v = 0) ∧
          ∀ i ≤ m, S (32*n) i (w n) = 0) ∧
        realLog (32*n) (w n) = 0 ∧ 0 < Q (32*n) (w n) ∧
        (height (32*n) (w n):ℝ) ≤ exp (406 * ((32*n:ℕ):ℝ)) ∧
        0 < J (32*n) (w n) ∧
        (J (32*n) (w n):ℝ) = exp ((-5/6 + ε n) * ((32*n:ℕ):ℝ)) := by
  obtain ⟨w,hw,ht⟩ := sharp_upper
  let t (n : ℕ) := log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)
  refine ⟨w,fun n => t n - (-5/6),?_,?_⟩
  · simpa only [sub_self] using ht.sub_const (-5/6)
  filter_upwards [hw,eventually_ge_atTop 1] with n hv hn
  obtain ⟨ha,hq,hj,hh⟩ := hv
  refine ⟨fun m hm => ⟨fun v h hv => ha.support v h (hv.trans hm),
    fun i hi => ha.moments i (hi.trans hm)⟩,
    (log_equations _ _).mpr ha.logs,hq,hh,hj,?_⟩
  have hu : ((32*n:ℕ):ℝ) ≠ 0 := by positivity
  have hp : 0 < (J (32*n) (w n):ℝ) := by exact_mod_cast hj
  rw [add_comm (-5/6:ℝ),sub_add_cancel]
  unfold t
  rw [div_mul_cancel₀ _ hu,abs_of_pos hp,exp_log hp]

end Moments
