module
public import Moments.Exponent

@[expose] public section
open Finset Real Filter Topology
namespace Moments
noncomputable section

def side (u : ℕ) (a : ℕ → ℕ) := ∏ v ∈ Icc 1 u, v ^ a v

lemma side_pos (u : ℕ) (a : ℕ → ℕ) : 0 < side u a :=
  prod_pos fun _v hv => pow_pos (mem_Icc.mp hv).1 _

lemma log_side (u : ℕ) (a : ℕ → ℕ) :
    log (side u a) = ∑ v ∈ Icc 1 u, (a v:ℝ) * log v := by
  unfold side
  rw [Nat.cast_prod, Real.log_prod]
  · simp [log_pow]
  · intro v hv
    have hv' : 0 < v := (mem_Icc.mp hv).1
    positivity

lemma ord_side (u : ℕ) (a : ℕ → ℕ) (p : ℕ) :
    (side u a).factorization p = ∑ v ∈ Icc 1 u, a v * v.factorization p := by
  unfold side
  rw [Nat.factorization_prod_apply (by
    intro v hv; exact (pow_pos (mem_Icc.mp hv).1 _).ne')]
  simp [Nat.factorization_pow, smul_apply]

def realLog (u : ℕ) (w : Vec) : ℝ := ∑ v ∈ Icc 1 u, (w v:ℝ) * log v

theorem log_equations (u : ℕ) (w : Vec) :
    realLog u w = 0 ↔ ∀ p : ℕ, p.Prime → L u p w = 0 := by
  let a := fun v => (w v).toNat
  let b := fun v => (-w v).toNat
  have he (v : ℕ) : w v = (a v:ℤ) - (b v:ℤ) := by unfold a b; omega
  have diff : realLog u w = log (side u a) - log (side u b) := by
    rw [log_side, log_side, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by rw [he v, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, sub_mul]
  have diff' (p : ℕ) : L u p w = ((side u a).factorization p:ℚ) -
      ((side u b).factorization p:ℚ) := by
    rw [ord_side, ord_side, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by rw [he v]; push_cast; ring
  have ha := side_pos u a
  have hb := side_pos u b
  rw [diff, sub_eq_zero, Real.log_injOn_pos.eq_iff
    (by exact_mod_cast ha : (0:ℝ) < side u a) (by exact_mod_cast hb : (0:ℝ) < side u b),
    Nat.cast_inj]
  constructor
  · intro e p _
    rw [diff', e, sub_self]
  · intro H
    have eq (p) (hp : Nat.Prime p) :
        (side u a).factorization p = (side u b).factorization p := by
      have e := H p hp
      rw [diff',sub_eq_zero] at e
      exact_mod_cast e
    exact Nat.dvd_antisymm
      ((Nat.factorization_prime_le_iff_dvd ha.ne' hb.ne').mp fun p hp => (eq p hp).le)
      ((Nat.factorization_prime_le_iff_dvd hb.ne' ha.ne').mp fun p hp => (eq p hp).ge)

/-- Direct statement using logarithms of real integers, with no valuation hypothesis. -/
theorem lower_logarithmic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, ∀ w : Vec, realLog u w = 0 → S u 0 w = 0 → J u w ≠ 0 →
        exp ((-5/6 - ε) * u) ≤ |(J u w : ℝ)| := by
  filter_upwards [five_sixths_lower he] with u hu
  intro w hl hs hj
  exact hu 0 w ⟨fun v hv hv0 => by have := (mem_Icc.mp hv).1; omega,
    fun i hi => by simpa [show i = 0 by omega] using hs, (log_equations u w).mp hl⟩ hj

end
end Moments
