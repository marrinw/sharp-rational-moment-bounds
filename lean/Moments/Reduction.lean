module
public import Moments.Assembly
public import Moments.Exponent

@[expose] public section

/-! A quantitative reduction to local, mass-zero components.
The data do not include a small value of J or any bound on the gcd. -/
open Finset Filter Topology Real
namespace Moments
noncomputable section

def target (u : ℕ) := primorial (u/2) * primorial (u/3)
def allowance (u E : ℕ) : ℝ :=
  log 3 + log (u/3).lcmUpto - log (primorial (u/3)) + 2 * log E -
  log (primorial (u/2)) - log (primorial (u/3))

/-- The prime powers specified by the local data must survive in any generator. -/
lemma den_multiple {x y : ℚ} {c : ℤ} (h : y = x * c) : y.den ∣ x.den := by
  rw [h]
  simpa using Rat.mul_den_dvd x (c:ℚ)

lemma numerator_control {x : ℚ} {u E : ℕ}
    (hden : target u ∣ E * x.den)
    (hseed : ∃ t : ℤ, x * t = ((3 * (u/3).lcmUpto : ℕ):ℚ)) :
    x.num.natAbs * primorial (u/3) ∣ 3 * (u/3).lcmUpto * E := by
  obtain ⟨t,ht⟩ := hseed
  have ht' : x.num.natAbs ∣ 3 * (u/3).lcmUpto * x.den := by
    have he : x.num * t = ((3 * (u/3).lcmUpto : ℕ):ℤ) * x.den := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [← Rat.mul_den_eq_num]
      push_cast at ht
      linear_combination (x.den:ℚ) * ht
    have hd : x.num ∣ ((3 * (u/3).lcmUpto : ℕ):ℤ) * x.den := ⟨t,he.symm⟩
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
  have hn := x.reduced.dvd_of_dvd_mul_right ht'
  have hp : primorial (u/3) ∣ E * x.den :=
    (dvd_mul_left _ (primorial (u/2))).trans hden
  have hd : x.num.natAbs * primorial (u/3) ∣
      (3 * (u/3).lcmUpto * E) * x.den := by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul hn hp
  obtain ⟨z,hz⟩ := Nat.primorial_dvd_lcmUpto (u/3)
  rw [hz, show 3 * (primorial (u/3) * z) * E =
      3*z*E*primorial (u/3) by ring, mul_right_comm] at hd
  have hz' := x.reduced.dvd_of_dvd_mul_right
    ((Nat.mul_dvd_mul_iff_right (primorial_pos _)).mp hd)
  rw [hz, show 3 * (primorial (u/3) * z) * E = 3*z*E*primorial (u/3) by ring]
  exact mul_dvd_mul_right hz' _

lemma generator_log {x : ℚ} {u E : ℕ} (hx : 0 < x) (hE : 0 < E)
    (hden : target u ∣ E * x.den)
    (hseed : ∃ t : ℤ, x * t = ((3 * (u/3).lcmUpto : ℕ):ℚ)) :
    log |(x:ℝ)| ≤ allowance u E := by
  have hn := Nat.le_of_dvd (mul_pos (mul_pos (by decide : 0 < 3)
    (Nat.lcmUpto_pos _)) hE) (numerator_control hden hseed)
  have hd := Nat.le_of_dvd (mul_pos hE x.den_pos) hden
  have ep : (0:ℝ) < E := by exact_mod_cast hE
  have dp : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have np : (0:ℝ) < (x.num.natAbs:ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx.ne')
  have sp : (0:ℝ) < (u/3).lcmUpto := by exact_mod_cast Nat.lcmUpto_pos _
  have p2 : (0:ℝ) < primorial (u/2) := by exact_mod_cast primorial_pos _
  have p3 : (0:ℝ) < primorial (u/3) := by exact_mod_cast primorial_pos _
  have h1 := log_le_log (by positivity : 0 < (x.num.natAbs:ℝ) * primorial (u/3))
    (show (x.num.natAbs:ℝ) * primorial (u/3) ≤ 3 * ((u/3).lcmUpto:ℝ) * E by exact_mod_cast hn)
  have h2 := log_le_log (by positivity : 0 < (primorial (u/2):ℝ) * primorial (u/3))
    (show (primorial (u/2):ℝ) * primorial (u/3) ≤ (E:ℝ) * x.den by
      unfold target at hd; exact_mod_cast hd)
  rw [log_mul np.ne' p3.ne', log_mul (by positivity) ep.ne', log_mul (by norm_num) sp.ne'] at h1
  rw [log_mul p2.ne' p3.ne', log_mul ep.ne' dp.ne'] at h2
  have he : |(x:ℝ)| = x.num.natAbs / (x.den:ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos dp]
    simp
  rw [he, log_div np.ne' dp.ne']
  unfold allowance
  linarith

/-- Input to the global argument. B can be any common denominator. -/
structure Pieces (u m E : ℕ) where
  s : Finset ℕ
  w : ℕ → Vec
  a : ℕ → ℤ
  B : ℤ
  H : ℤ
  M : ℤ
  k : ℕ
  base : Vec
  Bpos : 0 < B
  index : k ∈ s
  nonzero : a k ≠ 0
  admissible : ∀ i ∈ s, Admissible u m (w i)
  zero : ∀ i ∈ s, Q u (w i) = 0
  bound : ∀ i ∈ s, height u (w i) ≤ H
  scaled : ∀ i ∈ s, (B:ℚ) * J u (w i) = a i
  size : ∀ i ∈ s, |a i| ≤ M
  cover : target u ∣ E * s.lcm (fun i => (J u (w i)).den)
  seed : ∃ t : ℤ, J u (w k) * t = ((3 * (u/3).lcmUpto : ℕ):ℚ)
  base_ok : Admissible u m base
  base_pos : 0 < Q u base

def Pieces.cap {u m E : ℕ} (f : Pieces u m E) : ℤ :=
  |(f.s.gcd f.a : ℤ) * (J u f.base).den| * height u f.base +
  |1 - (J u f.base).num * f.B| * (f.s.card * (f.H * cost f.s.card f.M))

theorem from_pieces {u m E : ℕ} (f : Pieces u m E) (hE : 0 < E) :
    ∃ w, Admissible u m w ∧ 0 < Q u w ∧ 0 < J u w ∧ height u w ≤ f.cap ∧
      log |(J u w : ℝ)| ≤ allowance u E := by
  obtain ⟨v,hv,hq,hj,hht⟩ :=
    assemble f.index f.nonzero f.size f.admissible f.zero f.bound f.scaled
  have nonneg (s : Finset ℕ) : 0 ≤ s.gcd f.a := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [gcd_insert]; exact Int.gcd_nonneg _ _
  have hg : 0 < f.s.gcd f.a := lt_of_le_of_ne (nonneg _)
    (gcd_ne_zero_iff.mpr ⟨_, f.index, f.nonzero⟩).symm
  have hb : (0:ℚ) < f.B := by exact_mod_cast f.Bpos
  have hvp : 0 < J u v := pos_of_mul_pos_right (hj.symm ▸ (show (0:ℚ) < ↑(f.s.gcd f.a : ℤ)
    by exact_mod_cast hg)) hb.le
  have mult (i) (hi : i ∈ f.s) : ∃ t : ℤ, J u (f.w i) = J u v * t := by
    obtain ⟨t,ht⟩ := Finset.gcd_dvd (f := f.a) hi
    refine ⟨t, mul_left_cancel₀ hb.ne' ?_⟩
    rw [f.scaled i hi, ht, Int.cast_mul, ← mul_assoc, hj]
  have cover : target u ∣ E * (J u v).den := by
    apply f.cover.trans
    apply Nat.mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨t,ht⟩ := mult i hi
    exact den_multiple ht
  obtain ⟨d,hd⟩ := mult f.k f.index
  obtain ⟨t,ht⟩ := f.seed
  rw [hd, mul_assoc, ← Int.cast_mul] at ht
  have hl := generator_log hvp hE cover ⟨d*t,ht⟩
  have base_eq : (((J u f.base).den:ℤ):ℚ)*J u f.base = ((J u f.base).num:ℚ) := by
    simp
  obtain ⟨w,hw,_,hp,he,hh⟩ := anchor hv f.base_ok hq f.base_pos hg
    (by exact_mod_cast (J u f.base).den_pos : (0:ℤ) < (J u f.base).den) hj base_eq
  exact ⟨w,hw,hp,he.symm ▸ hvp,hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hht (abs_nonneg _))),he.symm ▸ hl⟩

theorem lcm_floor_ratio {d : ℕ} (hd : 0 < d) :
    Tendsto (fun u : ℕ => log (Nat.lcmUpto (u/d)) / (u:ℝ)) atTop (𝓝 (1 / (d:ℝ))) := by
  have ht : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*d)] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr hn
  have r := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hd)).div_const (d:ℝ)
  have a := (Nat.tendsto_log_lcmUpto_div_atTop.comp ht).mul r
  simp only [sub_zero, one_mul, Function.comp_def] at a
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have h1 : (0:ℝ) < ↑(n/d) := by exact_mod_cast Nat.div_pos hn hd
  have h2 : (0:ℝ) < n := by exact_mod_cast hd.trans_le hn
  have h3 : (0:ℝ) < d := by exact_mod_cast hd
  have e : (↑(n%d):ℝ) + d * (↑(n/d):ℝ) = n := by exact_mod_cast Nat.mod_add_div n d
  field_simp
  linear_combination -log (Nat.lcmUpto (n/d)) * e


theorem allowance_limit {U E : ℕ → ℕ} (hu : Tendsto U atTop atTop)
    (he : Tendsto (fun n => log (E n) / (U n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => allowance (U n) (E n) / U n) atTop (𝓝 (-5/6:ℝ)) := by
  have h3 := (log_floor_ratio (d:=3) (by decide)).comp hu
  have h2 := (log_floor_ratio (d:=2) (by decide)).comp hu
  have hl := (lcm_floor_ratio (d:=3) (by decide)).comp hu
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (log 3)).comp hu
  have h := (((((hc.add hl).sub h3).add (he.const_mul 2)).sub h2).sub h3)
  simp only [Function.comp_def] at h
  convert h.congr (fun n => show _ = allowance (U n) (E n) / U n from by
    unfold allowance; ring) using 2
  norm_num

/-- Reduction of sharpness to local input at the paper's exact sequence of levels. -/
theorem sharp_from_local {E : ℕ → ℕ} {C : ℝ}
    (he : Tendsto (fun n => log (E n) / ((32*n:ℕ):ℝ)) atTop (𝓝 0))
    (data : ∀ᶠ n : ℕ in atTop, 0 < E n ∧
      ∃ f : Pieces (32*n) (6*n) (E n), (f.cap : ℝ) ≤ exp (C * ((32*n:ℕ):ℝ))) :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp (C * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  classical
  have hu : Tendsto (fun n : ℕ => 32*n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn using by omega
  let good := fun (n : ℕ) (v : Vec) => Admissible (32*n) (6*n) v ∧
      0 < Q (32*n) v ∧ 0 < J (32*n) v ∧
      (height (32*n) v:ℝ) ≤ exp (C * ((32*n:ℕ):ℝ)) ∧
      log |(J (32*n) v:ℝ)| ≤ allowance (32*n) (E n)
  have avail : ∀ᶠ n in atTop, ∃ v, good n v := by
    filter_upwards [data] with n hn
    obtain ⟨he',f,hf⟩ := hn
    obtain ⟨v,hv,hq,hj,ht,hb⟩ := from_pieces f he'
    exact ⟨v,hv,hq,hj,(Int.cast_le.mpr ht).trans hf,hb⟩
  let w := fun n => if h : ∃ v, good n v then Classical.choose h else (0:Vec)
  have hw : ∀ᶠ n in atTop, good n (w n) := by
    filter_upwards [avail] with n hn
    simpa only [w, dite_eq_left hn] using Classical.choose_spec hn
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw] with n hn
    exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩
  · have low := (budget_limit.comp hu).neg
    rw [← neg_div] at low
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (allowance_limit hu he)
    · filter_upwards [hw, eventually_ge_atTop 1] with n hn hn1
      simp only [Function.comp_apply]
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (log_lower hn.1 (by omega) hn.2.2.1.ne') (by positivity)
    · filter_upwards [hw] with n hn
      exact div_le_div_of_nonneg_right hn.2.2.2.2 (by positivity)

end
end Moments
