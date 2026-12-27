module
public import Moments.Short
public import Moments.Obstruction

@[expose] public section
open Finset
namespace Moments
noncomputable section

def rescale (B p : ℕ) (z : Vec) : Vec :=
  fun v => ∑ b ∈ Icc 1 B, if b*p = v then z b else 0

lemma rescale_apply {B u p : ℕ} (hp : 0 < p) (hu : B*p ≤ u) (z : Vec) (f : ℕ → ℚ) :
    (∑ v ∈ Icc 1 u, (rescale B p z v:ℚ) * f v) =
      ∑ b ∈ Icc 1 B, (z b:ℚ) * f (b*p) := by
  simp only [rescale, Int.cast_sum, Int.cast_ite, Int.cast_zero, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hb
  have h : b*p ∈ Icc 1 u := mem_Icc.mpr ⟨by nlinarith, (Nat.mul_le_mul_right _ h2).trans hu⟩
  simp [h]

lemma rescale_height {B u p : ℕ} (hp : 0 < p) (hu : B*p ≤ u) (z : Vec) :
    height u (rescale B p z) ≤ height B z := by
  unfold height rescale
  refine (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hb
  have h : b*p ∈ Icc 1 u := mem_Icc.mpr ⟨by nlinarith, (Nat.mul_le_mul_right _ h2).trans hu⟩
  simp [apply_ite abs, h]

lemma rescale_rest {B u p i : ℕ} (hp : p.Prime) (hu : B*p ≤ u)
    {z : Vec} (hz : Q B z = 0) (hi : ¬ p ∣ i) :
    Local p (S u i (rescale B p z) / (p:ℚ)) := by
  have h0 : (i:ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by rintro rfl; exact hi (dvd_zero _))
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : (∑ b ∈ Icc 1 B, (z b:ℚ)) = 0 := by exact_mod_cast hz
  unfold S
  simp only [div_eq_mul_inv]
  rw [rescale_apply hp.pos hu, ← add_zero (∑ b ∈ Icc 1 B, _),
    ← zero_div (i:ℚ), ← hs, Finset.sum_div, ← Finset.sum_add_distrib,Finset.sum_mul]
  apply local_sum hp
  intro b hb
  have hd : ¬ (p:ℤ) ∣ ((b*p:ℕ):ℤ) - i := by
    intro e
    have h : (p:ℤ) ∣ ((b*p:ℕ):ℤ) := by exact_mod_cast dvd_mul_left p b
    apply hi
    have he := dvd_sub h e
    rw [sub_sub_cancel] at he
    exact_mod_cast he
  have hn : ((b*p:ℕ):ℚ) - i ≠ 0 := by
    intro h
    have hh : ((b*p:ℕ):ℤ) - i = 0 := by exact_mod_cast h
    exact hd (hh ▸ dvd_zero _)
  have hx : Local p ((z b:ℚ) / (((b*p:ℕ):ℚ) - i)) := by
    intro h
    apply hd
    have e := Rat.den_dvd (z b) (((b*p:ℕ):ℤ) - i)
    rw [Rat.divInt_eq_div, Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at e
    exact (Int.natCast_dvd_natCast.mpr h).trans e
  have hy := local_quot (b:ℤ) hi
  rw [Int.cast_natCast] at hy
  convert local_prod hp hx hy using 1
  field_simp
  push_cast
  ring

/-- Rescaling also transports a prescribed nonzero logarithm profile. -/
theorem rescale_data {B u p m : ℕ} (hp : p.Prime) (hu : B*p ≤ u)
    {z : Vec} (hs : ∀ b ∈ Icc 1 B, b ≤ m/p → z b = 0)
    (hmom : ∀ d ≤ m/p, S B d z = 0) (hq : Q B z = 0) :
    let w := rescale B p z
    (∀ v ∈ Icc 1 u, v ≤ m → w v = 0) ∧ Q u w = 0 ∧
    (∀ q : ℕ, q.Prime → L u q w = L B q z) ∧ height u w ≤ height B z ∧
    (p:ℚ)^2 * J u w = J B z ∧
    (∀ i ≤ m, p ∣ i → S u i w = 0) ∧
    (∀ i ≤ m, Local p (S u i w / (p:ℚ))) := by
  let w := rescale B p z
  have he := rescale_apply hp.pos hu z
  have hz' : (∑ b ∈ Icc 1 B, (z b:ℚ)) = 0 := by exact_mod_cast hq
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm (i : ℕ) (hi : i ≤ m) (hd : p ∣ i) : S u i w = 0 := by
    obtain ⟨d,rfl⟩ := hd
    have ht := hmom d ((Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm]))
    unfold S w
    simp only [div_eq_mul_inv]
    rw [he]
    refine Eq.trans ?_ (show S B d z / (p:ℚ) = 0 by rw [ht,zero_div])
    unfold S
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro b _
    push_cast
    rw [mul_comm (p:ℚ) (d:ℚ), ← sub_mul, ← div_eq_mul_inv, div_mul_eq_div_div]
  refine ⟨?_,?_,?_,rescale_height hp.pos hu z,?_,hm,?_⟩
  · intro v _ hv
    unfold rescale
    apply sum_eq_zero
    intro b hb
    split
    · rename_i e
      exact hs b hb ((Nat.le_div_iff_mul_le hp.pos).mpr (e.trans_le hv))
    · rfl
  · apply Int.cast_injective (α:=ℚ)
    simpa [Q] using (he (fun _ => 1)).trans (by simpa using hz')
  · intro q _
    unfold L
    rw [he]
    have h : (∑ b ∈ Icc 1 B, (z b:ℚ) * ((b*p).factorization q:ℚ)) =
        L B q z + (∑ b ∈ Icc 1 B, (z b:ℚ)) * p.factorization q := by
      unfold L
      rw [Finset.sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro b hb
      have hb' : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hb).1
      rw [Nat.factorization_mul hb' hp.ne_zero, add_apply, Nat.cast_add, mul_add]
    rw [h,hz',zero_mul,add_zero]
    rfl
  · unfold J
    simp only [div_eq_mul_inv]
    rw [he,Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    push_cast
    rw [mul_pow,mul_inv_rev]
    field_simp
  · intro i hi
    by_cases hd : p ∣ i
    · change Local p (S u i w / (p:ℚ))
      rw [hm i hi hd]
      simp [Local,hp.not_dvd_one]
    exact rescale_rest hp hu hq hd

/-- The data required before applying the first lifting criterion in Lemma 3.3. -/
theorem rescale_start {B u p m : ℕ} (hp : p.Prime) (hu : B*p ≤ u)
    {z : Vec} (hz : Admissible B (m/p) z) (hq : Q B z = 0) :
    let w := rescale B p z
    (∀ v ∈ Icc 1 u, v ≤ m → w v = 0) ∧ Q u w = 0 ∧
    (∀ q : ℕ, q.Prime → L u q w = 0) ∧ height u w ≤ height B z ∧
    (p:ℚ)^2 * J u w = J B z ∧
    (∀ i ≤ m, p ∣ i → S u i w = 0) ∧
    (∀ i ≤ m, Local p (S u i w / (p:ℚ))) := by
  obtain ⟨hs,hm,hl,hh,hj,hv,hd⟩ := rescale_data hp hu hz.support hz.moments hq
  exact ⟨hs,hm,fun q h => (hl q h).trans (hz.logs q h),hh,hj,hv,hd⟩

/-- A single threshold works for all 23 short systems, simultaneously
    controlling the height and excluding bad numerator and denominator primes. -/
theorem uniform_short :
    ∃ N : ℕ, ∀ a : ℕ, 1 ≤ a → a ≤ 23 → ∃ z, Short.Solves a z ∧
      height (Short.bound a) z ≤ (N:ℤ) ∧
      ∀ p : ℕ, N < p → Local p (J (Short.bound a) z) ∧
        ¬ p ∣ (J (Short.bound a) z).num.natAbs := by
  classical
  let s := Icc 1 23
  have h (a : ℕ) : ∃ z, a ∈ s → Short.Solves a z := by
    by_cases ha : a ∈ s
    · obtain ⟨z,hz⟩ := Short.short_cases a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hs => (ha hs).elim⟩
  choose z hz using h
  let val := fun a => J (Short.bound a) (z a)
  let bound := fun a => (height (Short.bound a) (z a)).natAbs +
      (val a).den + (val a).num.natAbs
  refine ⟨s.sup bound,fun a h1 h2 => ?_⟩
  have ha : a ∈ s := mem_Icc.mpr ⟨h1,h2⟩
  have hle := Finset.le_sup (f:=bound) ha
  change (height (Short.bound a) (z a)).natAbs + (J (Short.bound a) (z a)).den +
    (J (Short.bound a) (z a)).num.natAbs ≤ s.sup bound at hle
  refine ⟨z a,hz a ha,by omega,fun p hp => ⟨?_,?_⟩⟩
  · exact Nat.not_dvd_of_pos_of_lt (Rat.den_pos _) (by omega)
  · exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr
      (Rat.num_ne_zero.mpr (hz a ha).2.2)) (by omega)

theorem scaled_short :
    ∃ N : ℕ, ∀ (p m u : ℕ), p.Prime → N < p → 1 ≤ m/p → m/p ≤ 23 →
      Short.bound (m/p) * p ≤ u →
      ∃ w, (∀ v ∈ Icc 1 u, v ≤ m → w v = 0) ∧ Q u w = 0 ∧
        (∀ q : ℕ, q.Prime → L u q w = 0) ∧ height u w ≤ (N:ℤ) ∧
        (∀ i ≤ m, p ∣ i → S u i w = 0) ∧ (∀ i ≤ m, Local p (S u i w / (p:ℚ))) ∧
        Local p ((p:ℚ)^2 * J u w) ∧ ¬ p ∣ ((p:ℚ)^2 * J u w).num.natAbs := by
  obtain ⟨N,hN⟩ := uniform_short
  refine ⟨N,fun p m u hp hn h1 h2 hu => ?_⟩
  obtain ⟨z,⟨hz,hq,_⟩,hb,hj⟩ := hN (m/p) h1 h2
  obtain ⟨hs,hq',hl,hh,he,hm,hr⟩ := rescale_start hp hu hz hq
  exact ⟨_,hs,hq',hl,hh.trans hb,hm,hr,by rw [he]; exact hj p hn⟩

end
end Moments
