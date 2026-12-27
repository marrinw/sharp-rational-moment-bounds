module
public import Moments.Family

@[expose] public section
open Filter Topology Real
namespace Moments
noncomputable section

/-- Pay for all primes through k and all primes in (m,m+k]. -/
def omitted (m k : ℕ) := (primorial k * (primorial (m+k) / primorial m))^2

theorem omitted_pos (m k : ℕ) : 0 < omitted m k := by
  have hd := primorial_dvd_primorial (Nat.le_add_right m k)
  have h := Nat.le_of_dvd (primorial_pos _) hd
  exact pow_pos (mul_pos (primorial_pos _) (Nat.div_pos h (primorial_pos _))) _

theorem omitted_covers {p m k : ℕ} (hp : p.Prime)
    (h : p ≤ k ∨ m < p ∧ p ≤ m+k) : p^2 ∣ omitted m k := by
  apply pow_dvd_pow_of_dvd
  rcases h with h|⟨hl,hr⟩
  · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h) _
  have hd := primorial_dvd_primorial (Nat.le_add_right m k)
  have h' := hp.dvd_primorial_iff.mpr hr
  rw [← Nat.div_mul_cancel hd] at h'
  exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp h').resolve_right
    (fun hh => hl.not_ge (hp.dvd_primorial_iff.mp hh))) _

lemma primorial_scale {k : ℕ → ℕ} {a : ℝ} (ht : Tendsto k atTop atTop)
    (hk : Tendsto (fun n => (k n:ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun n => log (primorial (k n)) / (n:ℝ)) atTop (𝓝 a) := by
  have h := (Nat.tendsto_log_primorial_div_atTop.comp ht).mul hk
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  exact div_mul_div_cancel₀ (by exact_mod_cast (by omega : k n ≠ 0) : (k n:ℝ) ≠ 0)

theorem omitted_limit {k : ℕ → ℕ} (ht : Tendsto k atTop atTop)
    (hk : Tendsto (fun n => (k n:ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => log (omitted (6*n) (k n)) / ((32*n:ℕ):ℝ)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n : ℕ => 6*n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn using by omega
  have hu : Tendsto (fun n : ℕ => 6*n+k n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn using by omega
  have hf : Tendsto (fun n : ℕ => ((6*n:ℕ):ℝ) / n) atTop (𝓝 6) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    field_simp
  have ha := primorial_scale hu ((hf.add hk).congr
    (fun n => by simp only [Nat.cast_add,add_div]))
  have h := (((primorial_scale ht hk).add (ha.sub (primorial_scale hm hf))).const_mul 2).div_const 32
  norm_num only [add_zero,sub_self,zero_add,mul_zero,zero_div] at h
  refine h.congr fun n => ?_
  let q := primorial (6*n+k n) / primorial (6*n)
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd (primorial_pos _)
    (primorial_dvd_primorial (Nat.le_add_right _ _))) (primorial_pos _)
  have he : (primorial (6*n+k n):ℝ) = (q:ℝ) * primorial (6*n) := by
    exact_mod_cast (Nat.div_mul_cancel (primorial_dvd_primorial (Nat.le_add_right (6*n) (k n)))).symm
  have hP (x : ℕ) : (0:ℝ) < primorial x := by exact_mod_cast primorial_pos _
  change _ = log (((primorial (k n)*q)^2:ℕ):ℝ) / ((32*n:ℕ):ℝ)
  rw [he,log_mul (by positivity) (hP _).ne',Nat.cast_pow,log_pow,Nat.cast_mul,
    log_mul (hP _).ne' (by positivity), Nat.cast_mul]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Local tasks at a single level. No compatibility between different prime
    witnesses, global family, gcd or excluded-prime product is required. -/
structure LocalTasks (u m k : ℕ) (H : ℤ) : Prop where
  room : (u:ℤ) + 1 ≤ H
  positive : ∃ w, Admissible u m w ∧ 0 < Q u w ∧ height u w ≤ H
  seed : ∃ w, Admissible u m w ∧ Q u w = 0 ∧ height u w ≤ H ∧
    ∃ t : ℤ, J u w * t = ((3 * (u/3).lcmUpto : ℕ):ℚ)
  prime : ∀ p : ℕ, p.Prime → p ≤ u/2 → k < p → (p ≤ m ∨ m+k < p) →
    ∃ w, Admissible u m w ∧ Q u w = 0 ∧ height u w ≤ H ∧
      p^(if p ≤ u/3 then 2 else 1 : ℕ) ∣ (J u w).den

theorem family_of_tasks {u m k : ℕ} {H : ℤ} (h : LocalTasks u m k H) :
    Nonempty (Family u m (omitted m k) H) := by
  classical
  obtain ⟨b,hb,hq,hb'⟩ := h.positive
  obtain ⟨v,hv,hm,hv',ht⟩ := h.seed
  let good := fun p : ℕ => p.Prime ∧ p ≤ u/2 ∧ k < p ∧ (p ≤ m ∨ m+k < p)
  have supply (p : ℕ) : ∃ w, Admissible u m w ∧ Q u w = 0 ∧ height u w ≤ H ∧
      (good p → p^(if p ≤ u/3 then 2 else 1 : ℕ) ∣ (J u w).den) ∧ (p = 0 → w = v) := by
    by_cases hp : good p
    · obtain ⟨w,hw,hwq,hw',hd⟩ := h.prime p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      exact ⟨w,hw,hwq,hw',fun _ => hd,fun z => (hp.1.ne_zero z).elim⟩
    · exact ⟨v,hv,hm,hv',fun z => (hp z).elim,fun _ => rfl⟩
  choose w hw using supply
  refine ⟨{
    s := Finset.range (u+1), w := w, k := 0, base := b
    index := by simp
    admissible := fun i _ => (hw i).1
    zero := fun i _ => (hw i).2.1
    bound := fun i _ => (hw i).2.2.1
    count := by simpa using h.room
    seed := by rw [(hw 0).2.2.2.2 rfl]; exact ht
    base_ok := hb
    base_pos := hq
    base_bound := hb'
    primes := ?_ }⟩
  intro p hp hp'
  by_cases g : good p
  · exact Or.inr ⟨p, Finset.mem_range.mpr (by omega), (hw p).2.2.2.1 g⟩
  · have z : p ≤ k ∨ m < p ∧ p ≤ m+k := by
      by_contra hz
      exact g ⟨hp,hp',by omega,by omega⟩
    exact Or.inl ((pow_dvd_pow p (by split <;> decide)).trans (omitted_covers hp z))

theorem sharp_from_tasks {k : ℕ → ℕ} {C : ℝ} (ht : Tendsto k atTop atTop)
    (hk : Tendsto (fun n => (k n:ℝ) / n) atTop (𝓝 0))
    (data : ∀ᶠ n : ℕ in atTop,
      ∃ H : ℤ, LocalTasks (32*n) (6*n) (k n) H ∧ (H : ℝ) ≤ exp (C * ((32*n:ℕ):ℝ))) :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp ((14 * max C 4) * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  apply sharp_from_family (E:=fun n => omitted (6*n) (k n)) (omitted_limit ht hk)
  filter_upwards [data] with n hn
  obtain ⟨H,h,hh⟩ := hn
  exact ⟨omitted_pos _ _,H,family_of_tasks h,hh⟩

end
end Moments
