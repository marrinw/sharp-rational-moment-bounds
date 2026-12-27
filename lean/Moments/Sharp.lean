module
public import Moments.OneBelow
public import Moments.TwoPoles

@[expose] public section
namespace Moments
open Filter Topology Real Exceptional

/-- In all six exceptional ranges the moment rows have full rank.
The cutoff 315 suffices for the finite-field comparisons. -/
theorem full_input (n : ℕ) : fullInput n := by
  intro p inst hl hn hu hs
  have hp := inst.out
  have hr : 32*n < 9*p ∨ 2*p ≤ 6*n ∧ 24*n < 9*p := by
    rcases hs with ⟨_,_,hb⟩|⟨ha,_,hb⟩
    · exact Or.inl ((Nat.div_lt_iff_lt_mul hp.pos).mp (show 32*n/p < 9 by omega))
    have a := (Nat.le_div_iff_mul_le hp.pos).mp (show 2 ≤ 6*n/p by omega)
    have b := (Nat.div_lt_iff_lt_mul hp.pos).mp (show 32*n/p < 12 by omega)
    exact Or.inr ⟨a,by omega⟩
  apply full_of_vanish hp hl hu (by omega) hn
  intro f h
  have hf := h.flat hn hr
  rcases hr with ha|⟨ht,ha⟩
  · exact vanish_one h hf hn ha
  exact vanish_two h hf ht ha

/-- The upper bound in Theorem 1.1, with explicit exponential height
and positive mass and derivative at all sufficiently large levels. -/
theorem sharp_upper :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp (406 * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) :=
  sharp_from_full (Eventually.of_forall full_input)

end Moments
