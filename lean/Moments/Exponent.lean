module
public import Moments.Denominator

@[expose] public section
open Filter Topology Real
namespace Moments
noncomputable section

def budget (u : ℕ) : ℝ :=
  2 * log u.lcmUpto + log (primorial (u/2)) + log (primorial (u/3)) - 2 * log (primorial u)

theorem log_floor_ratio {d : ℕ} (hd : 0 < d) :
    Tendsto (fun u : ℕ => log (primorial (u/d)) / (u:ℝ)) atTop (𝓝 (1 / (d:ℝ))) := by
  have ht : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*d)] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr hn
  have r := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hd)).div_const (d:ℝ)
  have a := (Nat.tendsto_log_primorial_div_atTop.comp ht).mul r
  simp only [sub_zero, one_mul, Function.comp_def] at a
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have h1 : (0:ℝ) < ↑(n/d) := by exact_mod_cast Nat.div_pos hn hd
  have h2 : (0:ℝ) < n := by exact_mod_cast hd.trans_le hn
  have h3 : (0:ℝ) < d := by exact_mod_cast hd
  have e : (↑(n%d):ℝ) + d * (↑(n/d):ℝ) = n := by exact_mod_cast Nat.mod_add_div n d
  field_simp
  linear_combination -log (primorial (n/d)) * e

theorem budget_limit : Tendsto (fun u : ℕ => budget u / u) atTop (𝓝 (5/6:ℝ)) := by
  have a := (((Nat.tendsto_log_lcmUpto_div_atTop.const_mul 2).add
      (log_floor_ratio (d:=2) (by decide))).add (log_floor_ratio (d:=3) (by decide))).sub
      (Nat.tendsto_log_primorial_div_atTop.const_mul 2)
  norm_num at a
  convert a.congr (fun n => show _ = budget n / n from by unfold budget; ring) using 2

theorem log_lower {u m : ℕ} {w : Vec} (h : Admissible u m w) (hu : 6 ≤ u) (hj : J u w ≠ 0) :
    -budget u ≤ log |(J u w : ℝ)| := by
  have hP (k : ℕ) : (0:ℝ) < primorial k := by exact_mod_cast primorial_pos k
  have hd : (0:ℝ) < (J u w).den := by exact_mod_cast (J u w).den_pos
  have hL : (0:ℝ) < u.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos u
  have ht := Nat.le_of_dvd (mul_pos (mul_pos (pow_pos (Nat.lcmUpto_pos u) 2)
      (primorial_pos _)) (primorial_pos _)) (denominator h hu)
  have hs : ((J u w).den:ℝ) * (primorial u:ℝ)^2 ≤
      (u.lcmUpto:ℝ)^2 * primorial (u/2) * primorial (u/3) := by exact_mod_cast ht
  have ha := hP u
  have hb := hP (u/2)
  have hlog := log_le_log (by positivity) hs
  rw [log_mul hd.ne' (by positivity), log_pow, log_mul (by positivity) (hP _).ne',
    log_mul (by positivity) (hP _).ne', log_pow] at hlog
  have hnum : (J u w).num ≠ 0 := by simpa using hj
  have hn : (1:ℝ) ≤ |((J u w).num:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |(J u w).num| from Int.add_one_le_of_lt (abs_pos.mpr hnum))
  have he : |((J u w).num:ℝ)| = |(J u w : ℝ)| * (J u w).den := by
    have hy : (J u w : ℝ) * ↑(J u w).den = ↑(J u w).num := by
      exact_mod_cast Rat.mul_den_eq_num (J u w)
    rw [← hy, abs_mul, abs_of_pos hd]
  rw [he] at hn
  have hz := log_nonneg hn
  rw [log_mul (by exact (abs_pos.mpr (by exact_mod_cast hj)).ne') hd.ne'] at hz
  unfold budget
  norm_num at hlog
  linarith

theorem five_sixths_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, ∀ (m : ℕ) (w : Vec), Admissible u m w → J u w ≠ 0 →
        exp ((-5/6 - ε) * u) ≤ |(J u w : ℝ)| := by
  filter_upwards [eventually_ge_atTop 6, budget_limit.eventually_lt_const
    (show (5:ℝ)/6 < 5/6 + ε by linarith)] with u hu hb
  intro m w hw hj
  have hu' : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have ht := (div_lt_iff₀ hu').mp hb
  apply (le_log_iff_exp_le (abs_pos.mpr (by exact_mod_cast hj))).mp
  linarith [log_lower hw hu hj]

end
end Moments
