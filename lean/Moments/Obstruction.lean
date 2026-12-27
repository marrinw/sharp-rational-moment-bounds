module
public import Moments.Exponent

@[expose] public section
open Finset Filter Topology Real
namespace Moments
noncomputable section

lemma local_sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : Local p x) (hy : Local p y) :
    Local p (x-y) := by
  intro hb
  exact (hp.dvd_mul.mp (hb.trans (Rat.sub_den_dvd x y))).elim hx hy

lemma local_prod {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : Local p x) (hy : Local p y) :
    Local p (x*y) := by
  intro hb
  exact (hp.dvd_mul.mp (hb.trans (Rat.mul_den_dvd x y))).elim hx hy

lemma local_quot {p b : ℕ} (z : ℤ) (h : ¬p ∣ b) : Local p ((z:ℚ)/b) :=
  fun bad => h (bad.trans (den_div _ _))

/-- Three-multiple obstruction: eliminate all exceptional columns by a rational identity. -/
theorem fourth_interval {u m p : ℕ} {w : Vec} (h : Admissible u m w)
    (hp : p.Prime) (hbig : 3 < p) (hm : p ≤ m) (hu : u < 5*p) :
    Local p (p * J u w) := by
  have eq : (p:ℚ) * J u w = p * J u w - 1/12*S u 0 w - 1/4*S u p w + L u p w / (24*p) := by
    rw [h.logs p hp, h.moments 0 (by simp), h.moments p hm]
    simp
  rw [eq,J,S,S,L,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply local_sum hp
  intro v hv
  simp only [Nat.cast_zero, sub_zero]
  by_cases hvm : v ≤ m
  · simp [h.support v hv hvm,Local,hp.not_dvd_one]
  have hvu := (mem_Icc.mp hv).2
  have hvp : p < v := by omega
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have p4 : 4 < p := by omega
  by_cases hd : p ∣ v
  · obtain ⟨k,rfl⟩ := hd
    have k1 : 1 < k := by nlinarith
    have k2 : k < 5 := by nlinarith
    have hf : (p*k).factorization p = 1 := by
      rw [Nat.factorization_mul hp.ne_zero (by omega), add_apply,
          hp.factorization_self,Nat.factorization_eq_zero_of_lt (show k < p by omega)]
    have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hf, Nat.cast_one, mul_one, Nat.cast_mul]
    have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl|rfl|rfl <;> push_cast <;>
      convert (show Local p 0 by simp [Local,hp.not_dvd_one]) using 1 <;>
      ring_nf <;> field_simp <;> ring
  · simp only [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, mul_zero, zero_div, add_zero]
    have hh : ¬ p ∣ 12 := by
      rw [show 12 = 3*4 from rfl, hp.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) hbig,
        Nat.not_dvd_of_pos_of_lt (by decide) p4⟩
    have h1 : Local p (1/12) := by simpa using local_quot (1:ℤ) hh
    have h2 : Local p (1/4) := by
      simpa using local_quot (1:ℤ) (Nat.not_dvd_of_pos_of_lt (by decide) p4)
    have h3 : ¬p ∣ v-p := by
      intro bad
      apply hd
      simpa [Nat.sub_add_cancel hvp.le] using Nat.dvd_add bad (dvd_refl p)
    rw [← Nat.cast_sub hvp.le]
    exact local_sub hp (local_sub hp
      (local_prod hp (by simp [Local,hp.not_dvd_one]) (local_J hp hd _))
      (local_prod hp h1 (local_quot _ hd))) (local_prod hp h2 (local_quot _ h3))

theorem extra_factor {u m : ℕ} {w : Vec} (h : Admissible u m w) (hu : 20 ≤ u) :
    (J u w).den * primorial u ^ 2 * primorial (min m (u/4)) ∣
      u.lcmUpto ^ 2 * primorial (u/2) * primorial (u/3) * primorial (u/5) := by
  have hL := Nat.lcmUpto_ne_zero u
  have hD := (J u w).den_ne_zero
  have hP := fun n => (primorial_pos n).ne'
  have hA := mul_ne_zero hD (pow_ne_zero 2 (hP u))
  have hB := mul_ne_zero (pow_ne_zero 2 hL) (hP (u/2))
  have hC := mul_ne_zero hB (hP (u/3))
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hA (hP _))
    (mul_ne_zero hC (hP _))).mp
  intro p hp
  rw [Nat.factorization_mul hA (hP _), Nat.factorization_mul hC (hP _),
    add_apply, add_apply, ord_primorial _ hp, ord_primorial _ hp]
  have h0 := ord_mono hA hC (denominator h (by omega)) p
  by_cases sel : p ≤ min m (u/4) ∧ u < 5*p
  · have hm := fourth_interval h hp (by omega) (by omega) sel.2
    have eq : J u w = (p * J u w) / (p:ℚ) := by
      have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    have hd : (J u w).den ∣ (p * J u w).den * p := by
      conv_lhs => rw [eq]
      rw [div_eq_mul_inv]
      simpa [Rat.den_inv,hp.ne_zero] using Rat.mul_den_dvd (p * J u w) ((p:ℚ)⁻¹)
    have b := ord_mono hD (mul_ne_zero (Rat.den_ne_zero _) hp.ne_zero) hd p
    rw [Nat.factorization_mul (Rat.den_ne_zero _) hp.ne_zero, add_apply,
      Nat.factorization_eq_zero_of_not_dvd hm, hp.factorization_self] at b
    rw [Nat.factorization_mul hD (pow_ne_zero 2 (hP u)), Nat.factorization_mul hB (hP (u/3)),
      Nat.factorization_mul (pow_ne_zero 2 hL) (hP (u/2))]
    have hh := ord_mono (hP u) hL (Nat.primorial_dvd_lcmUpto u) p
    rw [ord_primorial u hp] at hh
    simp only [Nat.factorization_pow, add_apply, smul_apply, smul_eq_mul, ord_primorial _ hp]
    split_ifs at * <;> omega
  · split_ifs <;> omega

theorem log_improved {u m : ℕ} {w : Vec} (h : Admissible u m w) (hu : 20 ≤ u) (hj : J u w ≠ 0) :
    -budget u + log (primorial (min m (u/4))) - log (primorial (u/5)) ≤ log |(J u w : ℝ)| := by
  have hP (k : ℕ) : (0:ℝ) < primorial k := by exact_mod_cast primorial_pos k
  have hd : (0:ℝ) < (J u w).den := by exact_mod_cast (J u w).den_pos
  have hL : (0:ℝ) < u.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos u
  have ht := Nat.le_of_dvd (mul_pos (mul_pos (mul_pos (pow_pos (Nat.lcmUpto_pos u) 2)
      (primorial_pos _)) (primorial_pos _)) (primorial_pos _)) (extra_factor h hu)
  have hs : ((J u w).den:ℝ) * (primorial u:ℝ)^2 * primorial (min m (u/4)) ≤
      (u.lcmUpto:ℝ)^2 * primorial (u/2) * primorial (u/3) * primorial (u/5) := by exact_mod_cast ht
  have ha := hP u
  have hb := hP (u/2)
  have h3 := hP (u/3)
  have hc := hP (min m (u/4))
  have hlog := log_le_log (by positivity) hs
  rw [log_mul (by positivity) hc.ne', log_mul hd.ne' (by positivity), log_pow, log_mul (by positivity) (hP _).ne', log_mul (by positivity) (hP _).ne',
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


/-- The asymptotic obstruction for any sequence of levels with density above 1/5. -/
theorem density_obstruction {U M : ℕ → ℕ} {τ ε : ℝ}
    (hu : Tendsto U atTop atTop)
    (hm : Tendsto (fun n => (M n : ℝ) / U n) atTop (𝓝 τ))
    (ht : 1/5 < τ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, Admissible (U n) (M n) w → J (U n) w ≠ 0 →
      -5/6 + min τ (1/4) - 1/5 - ε ≤ log |(J (U n) w : ℝ)| / U n := by
  let k := fun n => min (M n) (U n/4)
  have hf : Tendsto (fun n => ((U n/4 : ℕ):ℝ) / U n) atTop (𝓝 (1/4:ℝ)) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_mod_div_atTop_nhds_zero_nat (by decide : 0 < 4)).comp hu)).div_const 4
    simp only [Function.comp_def, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hu.eventually (eventually_ge_atTop 1)] with n hn
    have hn' : (0:ℝ) < U n := by exact_mod_cast hn
    have e : (↑(U n%4):ℝ) + 4 * (↑(U n/4):ℝ) = U n := by
      exact_mod_cast Nat.mod_add_div (U n) 4
    field_simp
    linarith
  have hk : Tendsto (fun n => (k n:ℝ) / U n) atTop (𝓝 (min τ (1/4))) := by
    refine (hm.min hf).congr fun n => ?_
    simp only [k, Nat.cast_min, div_eq_mul_inv, min_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (U n:ℝ)⁻¹)]
  have kt : Tendsto k atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hu
    have h' := h.atTop_mul_pos (by positivity : (0:ℝ) < min τ (1/4)) hk
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    refine h'.congr' ?_
    filter_upwards [hu.eventually (eventually_ge_atTop 1)] with n hn
    simp only [Function.comp_apply]
    have hn' : (0:ℝ) < U n := by exact_mod_cast hn
    field_simp
  have hp := (Nat.tendsto_log_primorial_div_atTop.comp kt).mul hk
  have lim := (((budget_limit.comp hu).neg).add hp).sub
    ((log_floor_ratio (d:=5) (by decide)).comp hu)
  simp only [Function.comp_def,one_mul] at lim
  norm_num at lim
  filter_upwards [lim.eventually_const_lt
      (show -5/6 + min τ (1/4) - 1/5 - ε < -(5/6) + min τ (1/4) - 1/5 by linarith),
      hu.eventually (eventually_ge_atTop 20),kt.eventually (eventually_ge_atTop 1)] with n h hn hn'
  intro w hw hj
  have hk' : (0:ℝ) < k n := by exact_mod_cast hn'
  rw [div_mul_div_cancel₀ hk'.ne', ← neg_div, ← add_div, ← sub_div] at h
  exact h.le.trans (div_le_div_of_nonneg_right (log_improved hw hn hj) (by positivity))

end
end Moments
