module
public import Moments.Reduction
public import Moments.Logarithms

@[expose] public section

open Finset Filter Topology Real
namespace Moments
noncomputable section

/-- For each prime either the omitted-prime product accounts for the loss
or one local component carries the full required power. -/
theorem local_cover {s : Finset ℕ} {d : ℕ → ℕ} {u E : ℕ}
    (hE : E ≠ 0) (hd : ∀ i ∈ s, d i ≠ 0)
    (loc : ∀ p : ℕ, p.Prime → p ≤ u/2 →
      let k : ℕ := if p ≤ u/3 then 2 else 1
      p^k ∣ E ∨ ∃ i ∈ s, p^k ∣ d i) :
    target u ∣ E * s.lcm d := by
  have hl : s.lcm d ≠ 0 := by simpa [Finset.lcm_eq_zero_iff] using hd
  have hp2 := (primorial_pos (u/2)).ne'
  have hp3 := (primorial_pos (u/3)).ne'
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hp2 hp3)
    (mul_ne_zero hE hl)).mp
  intro p hp
  rw [Nat.factorization_mul hp2 hp3, add_apply, ord_primorial _ hp, ord_primorial _ hp]
  by_cases h : p ≤ u/2
  · let k : ℕ := if p ≤ u/3 then 2 else 1
    have hv : p ^ k ∣ E * s.lcm d := by
      rcases loc p hp h with h1|⟨i,hi,h2⟩
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right (h2.trans (dvd_lcm hi)) _
    have hle := ord_mono (pow_ne_zero k hp.ne_zero) (mul_ne_zero hE hl) hv p
    rw [Nat.factorization_pow, smul_apply, hp.factorization_self, smul_eq_mul, mul_one] at hle
    unfold k at hle
    split_ifs at * <;> omega
  · split_ifs <;> omega

/-- Clearing the harmonic denominator changes the exponent by exactly 13/16. -/
theorem clearing_limit :
    Tendsto (fun n : ℕ => log (Nat.lcmUpto (26*n-1)) / ((32*n:ℕ):ℝ))
      atTop (𝓝 (13/16:ℝ)) := by
  have hu : Tendsto (fun n : ℕ => 26*n-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with n hn using by omega
  have h := (Nat.tendsto_log_lcmUpto_div_atTop.comp hu).mul
    (((tendsto_const_nhds (x := (26:ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 32)
  norm_num only [sub_zero, one_mul, Function.comp_def] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (0:ℝ) < ((26*n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < 26*n-1 by omega)
  have eq : ((26*n-1:ℕ):ℝ) = 26*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  rw [eq]

theorem cleared_exponent {w : ℕ → Vec}
    (hn : ∀ᶠ n in atTop, 0 < J (32*n) (w n))
    (ht : Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ))
      atTop (𝓝 (-5/6:ℝ))) :
    Tendsto (fun n => log (Nat.lcmUpto (26*n-1) * (J (32*n) (w n):ℝ)) /
        ((32*n:ℕ):ℝ)) atTop (𝓝 (-1/48:ℝ)) := by
  rw [show (-1:ℝ)/48 = 13/16 + -5/6 by norm_num]
  refine (clearing_limit.add ht).congr' ?_
  filter_upwards [hn] with n hn'
  have hj : (0:ℝ) < J (32*n) (w n) := by exact_mod_cast hn'
  have hd : (0:ℝ) < Nat.lcmUpto (26*n-1) := by exact_mod_cast Nat.lcmUpto_pos _
  rw [abs_of_pos hj, log_mul hd.ne' hj.ne', add_div]

end
end Moments
