module
public import Moments.Scaling

@[expose] public section
open Finset Filter Topology Real
namespace Moments
noncomputable section

lemma abs_moment (u : ℕ) (w : Vec) : |J u w| ≤ (height u w:ℚ) := by
  unfold J height
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  have h1 : (1:ℚ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
  rw [abs_div, Int.cast_abs, abs_of_nonneg (sq_nonneg (v:ℚ))]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ h1)

lemma scaled_small {w : Vec} {u D : ℕ} {a H : ℤ}
    (hh : height u w ≤ H) (hd : (D:ℤ) ≤ H) (he : (D:ℚ) * J u w = a) :
    |a| ≤ H^2 := by
  have h : |(a:ℚ)| ≤ (H:ℚ)^2 := by
    rw [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), sq]
    exact mul_le_mul (by exact_mod_cast hd) ((abs_moment _ _).trans (by exact_mod_cast hh))
      (abs_nonneg _) (by exact_mod_cast (Int.natCast_nonneg D).trans hd)
  exact_mod_cast h

/-- The only size controls here are the original heights and the number of components. -/
structure Family (u m E : ℕ) (H : ℤ) where
  s : Finset ℕ
  w : ℕ → Vec
  k : ℕ
  base : Vec
  index : k ∈ s
  admissible : ∀ i ∈ s, Admissible u m (w i)
  zero : ∀ i ∈ s, Q u (w i) = 0
  bound : ∀ i ∈ s, height u (w i) ≤ H
  count : (s.card:ℤ) ≤ H
  seed : ∃ t : ℤ, J u (w k) * t = ((3 * (u/3).lcmUpto : ℕ):ℚ)
  base_ok : Admissible u m base
  base_pos : 0 < Q u base
  base_bound : height u base ≤ H
  primes : ∀ p : ℕ, p.Prime → p ≤ u/2 →
    let d : ℕ := if p ≤ u/3 then 2 else 1
    p^d ∣ E ∨ ∃ i ∈ s, p^d ∣ (J u (w i)).den

lemma two_powers {H : ℤ} (hh : 2 ≤ H) {i j : ℕ} (h : i ≤ j) :
    H^i + H^j ≤ H^(j+1) := by
  rw [pow_succ]
  linarith [pow_le_pow_right₀ (by omega : 1 ≤ H) h,
    mul_le_mul_of_nonneg_left hh (pow_nonneg (by omega : 0 ≤ H) j)]

theorem cost_bound {u m E : ℕ} (f : Pieces u m E)
    (hh : 2 ≤ f.H) (hb : f.B ≤ f.H) (hm : f.M = f.H^2) (hs : (f.s.card:ℤ) ≤ f.H)
    (hw : height u f.base ≤ f.H) (hd : ((J u f.base).den:ℤ) ≤ f.H) :
    f.cap ≤ f.H^14 := by
  have hp : 0 < f.H := by omega
  have hg : |f.s.gcd f.a| ≤ f.H^2 := by
    rw [← hm]
    exact (Int.le_of_dvd (abs_pos.mpr f.nonzero)
      ((abs_dvd_abs _ _).mpr (Finset.gcd_dvd f.index))).trans (f.size _ f.index)
  have hn : |(J u f.base).num| ≤ f.H^2 := scaled_small hw hd (Rat.den_mul_eq_num _)
  have hc : cost f.s.card f.M ≤ f.H^7 := by
    rw [cost, hm]
    refine (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ f.H^2 * f.H^2)))).trans ?_
    rw [show f.H*(f.H^2*f.H^2) = f.H^5 by ring]
    exact (add_le_add le_rfl (two_powers hh (by decide : 2 ≤ 5))).trans
      (two_powers hh (by decide : 2 ≤ 6))
  have ha : |1 - (J u f.base).num * f.B| ≤ f.H^4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos f.Bpos]
    refine (add_le_add le_rfl (mul_le_mul hn hb f.Bpos.le (sq_nonneg _))).trans ?_
    simpa [pow_succ] using (two_powers hh (by decide : 0 ≤ 3))
  have h1 : |f.s.gcd f.a * ((J u f.base).den:ℤ)| * height u f.base ≤ f.H^4 := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have hw' : 0 ≤ height u f.base := sum_nonneg fun _ _ => abs_nonneg _
    calc
      _ ≤ f.H^2 * f.H * f.H := by gcongr
      _ = _ := by ring
  have h2 : |1 - (J u f.base).num * f.B| * (f.s.card * (f.H * cost f.s.card f.M)) ≤
      f.H^13 := by
    have hc' : 0 ≤ cost f.s.card f.M := by rw [cost,hm]; positivity
    calc
      _ ≤ f.H^4 * (f.H * (f.H * f.H^7)) := by gcongr
      _ = _ := by ring
  exact (add_le_add h1 h2).trans (two_powers hh (by decide : 4 ≤ 13))

theorem family_pieces {u m E : ℕ} {H R : ℤ} (f : Family u m E H)
    (he : 0 < E) (hh : H ≤ R) (hr : 2 ≤ R) (hl : ((u.lcmUpto^2:ℕ):ℤ) ≤ R) :
    ∃ g : Pieces u m E, g.cap ≤ R^14 := by
  let B := u.lcmUpto^2
  have bp : 0 < B := pow_pos (Nat.lcmUpto_pos _) _
  let a := fun i => ((B/(J u (f.w i)).den:ℕ):ℤ) * (J u (f.w i)).num
  have scale (i : ℕ) : (B:ℚ) * J u (f.w i) = a i := by
    unfold a
    rw [Int.cast_mul, Int.cast_natCast]
    conv_lhs => lhs; rw [← Nat.div_mul_cancel (show (J u (f.w i)).den ∣ B from coarse _ _),
      Nat.cast_mul]
    rw [mul_assoc,Rat.den_mul_eq_num]
  have nz : a f.k ≠ 0 := by
    intro ha
    have h := scale f.k
    rw [ha, Int.cast_zero] at h
    have hz := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast bp.ne')
    obtain ⟨t,ht⟩ := f.seed
    rw [hz,zero_mul] at ht
    have hp := Nat.lcmUpto_pos (u/3)
    exact (by positivity : (0:ℚ) < ↑(3 * (u/3).lcmUpto : ℕ)).ne ht
  let g : Pieces u m E := {
    s := f.s, w := f.w, k := f.k, base := f.base, B := B, H := R, M := R^2, a := a
    Bpos := by exact_mod_cast bp
    index := f.index
    nonzero := nz
    admissible := f.admissible
    zero := f.zero
    bound := fun i hi => (f.bound i hi).trans hh
    scaled := fun i _ => by rw [Int.cast_natCast]; exact scale i
    size := fun i hi => scaled_small ((f.bound i hi).trans hh) hl (scale i)
    cover := local_cover he.ne' (fun _ _ => Rat.den_ne_zero _) f.primes
    seed := f.seed
    base_ok := f.base_ok
    base_pos := f.base_pos }
  refine ⟨g,cost_bound g hr hl rfl (f.count.trans hh) (f.base_bound.trans hh) ?_⟩
  exact (Int.ofNat_le.mpr (Nat.le_of_dvd bp (coarse u f.base))).trans hl

lemma common_bound : ∀ᶠ u : ℕ in atTop,
    ((max 2 ((u.lcmUpto^2:ℕ):ℤ):ℤ):ℝ) ≤ exp (4 * (u:ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, Nat.tendsto_log_lcmUpto_div_atTop.eventually_lt_const
    (show (1:ℝ) < 2 by norm_num)] with u hu h
  have up : (1:ℝ) ≤ u := by exact_mod_cast hu
  have lp : (0:ℝ) < u.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos u
  have hl := (div_lt_iff₀ (by linarith : (0:ℝ) < u)).mp h
  push_cast
  refine max_le (by linarith [Real.add_one_le_exp (4*u)]) ?_
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  norm_num
  linarith

/-- Sharpness uses only per-prime witnesses, a seed and a positive-mass vector.
    No bound on a gcd, the common denominator or the combination cost is assumed. -/
theorem sharp_from_family {E : ℕ → ℕ} {C : ℝ}
    (he : Tendsto (fun n => log (E n) / ((32*n:ℕ):ℝ)) atTop (𝓝 0))
    (data : ∀ᶠ n : ℕ in atTop, 0 < E n ∧
      ∃ H : ℤ, Nonempty (Family (32*n) (6*n) (E n) H) ∧ (H : ℝ) ≤ exp (C * ((32*n:ℕ):ℝ))) :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp ((14 * max C 4) * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  apply sharp_from_local he
  have hu : Tendsto (fun n : ℕ => 32*n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn using by omega
  filter_upwards [data, hu.eventually common_bound] with n hn h
  obtain ⟨hp,H,⟨f⟩,hh⟩ := hn
  let u := 32*n
  let R := max H (max 2 ((u.lcmUpto^2:ℕ):ℤ))
  have hr : 2 ≤ R := le_max_of_le_right (le_max_left _ _)
  obtain ⟨g,hg⟩ := family_pieces f hp (le_max_left _ _) hr (le_max_of_le_right (le_max_right _ _))
  have hb : (R:ℝ) ≤ exp (max C 4 * (u:ℝ)) := by
    unfold R
    rw [Int.cast_max]
    exact max_le (hh.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg u))))
      (h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg u))))
  refine ⟨hp,g,(Int.cast_le.mpr hg).trans ?_⟩
  rw [Int.cast_pow,mul_assoc,show (14:ℝ) = ((14:ℕ):ℝ) by norm_num, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by exact_mod_cast (by omega : 0 ≤ R)) hb _

end
end Moments
