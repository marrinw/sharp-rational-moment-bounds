module
public import Moments.Middle
@[expose] public section
open Filter Topology Real
namespace Moments
noncomputable section

/-- Everything required for the sharp exponent except the six short ranges. -/
theorem sharp_from_six (rest : ∀ᶠ n : ℕ in atTop, sixInput n) :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp (406 * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  apply sharp_from_two_ranges _ rest
  filter_upwards [eventually_ge_atTop 3] with n hn using Cycles.middle_level hn

end
end Moments
