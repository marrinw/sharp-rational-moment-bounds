module
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The large-prime cancellation can be made termwise after adding two zero rows. -/
open Finset
namespace Moments
noncomputable section

abbrev Vec := ℕ → ℤ
def J (u : ℕ) (w : Vec) : ℚ := ∑ v ∈ Icc 1 u, (w v : ℚ) / v^2
def S (u i : ℕ) (w : Vec) : ℚ := ∑ v ∈ Icc 1 u, (w v : ℚ) / ((v : ℚ) - i)
def L (u p : ℕ) (w : Vec) : ℚ := ∑ v ∈ Icc 1 u, (w v : ℚ) * (v.factorization p : ℚ)
def Q (u : ℕ) (w : Vec) : ℤ := ∑ v ∈ Icc 1 u, w v
def height (u : ℕ) (w : Vec) : ℤ := ∑ v ∈ Icc 1 u, |w v|

structure Admissible (u m : ℕ) (w : Vec) : Prop where
  support : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0
  moments : ∀ i ≤ m, S u i w = 0
  logs : ∀ p : ℕ, p.Prime → L u p w = 0

lemma den_div (a : ℤ) (b : ℕ) : ((a : ℚ) / b).den ∣ b := by
  have h := Rat.den_dvd a (b : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast] at h
  exact Int.natCast_dvd_natCast.mp h

lemma den_sum {s : Finset ℕ} {f : ℕ → ℚ} {D : ℕ}
    (h : ∀ v ∈ s, (f v).den ∣ D) : (∑ v ∈ s, f v).den ∣ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h a (by simp))
      (ih fun v hv => h v (mem_insert_of_mem hv)))

lemma coarse (u : ℕ) (w : Vec) : (J u w).den ∣ u.lcmUpto ^ 2 := by
  apply den_sum
  intro v hv
  have d : v ∣ u.lcmUpto := dvd_lcm (f := id) hv
  simpa only [Nat.cast_pow] using (den_div (w v) (v^2)).trans (pow_dvd_pow_of_dvd d 2)

def Local (p : ℕ) (x : ℚ) := ¬ p ∣ x.den

lemma local_sum {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ v ∈ s, Local p (f v)) : Local p (∑ v ∈ s, f v) := by
  induction s using Finset.induction_on with
  | empty => simp [Local, hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    intro bad
    rcases hp.dvd_mul.mp (bad.trans (Rat.add_den_dvd _ _)) with h1 | h2
    · exact h a (by simp) h1
    · exact ih (fun v hv => h v (by simp [hv])) h2

lemma local_J {p v : ℕ} (hp : p.Prime) (hv : ¬p ∣ v) (z : ℤ) :
    Local p ((z : ℚ) / v^2) := by
  rw [← Nat.cast_pow]
  exact fun bad => hv (hp.dvd_of_dvd_pow (bad.trans (den_div z _)))

lemma big {u m p : ℕ} {w : Vec} (h : Admissible u m w) (hp : p.Prime) (hu : u < 2*p) :
    Local p (J u w) := by
  have eq : J u w = J u w - L u p w / (p:ℚ)^2 := by rw [h.logs p hp]; simp
  rw [eq, J, L, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply local_sum hp
  intro v hv
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
  by_cases hd : p ∣ v
  · obtain ⟨k,rfl⟩ := hd
    have hk : k = 1 := by nlinarith [hp.pos]
    simp [hk, hp.factorization_self, Local, hp.not_dvd_one]
  · simp only [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    exact local_J hp hd _

lemma medium {u m p : ℕ} {w : Vec} (h : Admissible u m w) (hp : p.Prime)
    (h2 : 2 < p) (hu : u < 3*p) : Local p (p * J u w) := by
  have eq : (p:ℚ) * J u w = p * J u w - 3/2 * S u 0 w + L u p w / (2*p) := by
    rw [h.logs p hp, h.moments 0 (by simp)]; simp
  rw [eq, J, S, L, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply local_sum hp
  intro v hv
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
  simp only [Nat.cast_zero, sub_zero]
  by_cases hd : p ∣ v
  · obtain ⟨k,rfl⟩ := hd
    have hk : k = 1 ∨ k = 2 := by
      have : k < 3 := by nlinarith [hp.pos]
      have : k ≠ 0 := by intro hk; simp [hk] at hv1
      omega
    have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hf : (p*2).factorization p = 1 := by
      rw [Nat.factorization_mul hp.ne_zero (by decide), add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_lt h2]
    rcases hk with rfl|rfl <;>
      simp only [mul_one, hp.factorization_self, hf, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] <;>
      convert (show Local p 0 by simp [Local, hp.not_dvd_one]) using 1 <;> field_simp <;> ring
  · simp only [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, mul_zero, zero_div, add_zero]
    have hv0 : (v:ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
    have e : (p:ℚ) * (w v / (v:ℚ)^2) - 3/2 * (w v / (v:ℚ)) =
        (((2*(p:ℤ)-3*v)*w v : ℤ) : ℚ) / ((2*v^2:ℕ):ℚ) := by
      push_cast; field_simp
    rw [e]
    intro bad
    rcases hp.dvd_mul.mp (bad.trans (den_div _ _)) with d | d
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) h2) d
    · exact hd (hp.dvd_of_dvd_pow d)

lemma ord_mono {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p :=
  (Nat.factorization_le_iff_dvd ha hb).mpr h p

lemma ord_primorial (u : ℕ) {p : ℕ} (hp : p.Prime) :
    (primorial u).factorization p = if p ≤ u then 1 else 0 := by
  by_cases h : p ≤ u
  · rw [ite_eq_left h, primorial, Nat.factorization_prod_apply (by
      intro x hx; exact (mem_filter.mp hx).2.ne_zero)]
    rw [Finset.sum_eq_single_of_mem p (by simp [hp, h])]
    · exact hp.factorization_self
    · intro q hq hne
      rw [(mem_filter.mp hq).2.factorization, Finsupp.single_eq_of_ne (Ne.symm hne)]
  · rw [ite_eq_right h, Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_primorial_iff.mp h)]

theorem denominator {u m : ℕ} {w : Vec} (h : Admissible u m w) (hu : 6 ≤ u) :
    (J u w).den * primorial u ^ 2 ∣
      u.lcmUpto ^ 2 * primorial (u/2) * primorial (u/3) := by
  have hL := Nat.lcmUpto_ne_zero u
  have hD := (J u w).den_ne_zero
  have hP := fun n => (primorial_pos n).ne'
  have hA := mul_ne_zero hD (pow_ne_zero 2 (hP u))
  have hB := mul_ne_zero (pow_ne_zero 2 hL) (hP (u/2))
  apply (Nat.factorization_prime_le_iff_dvd hA (mul_ne_zero hB (hP (u/3)))).mp
  intro p hp
  have mono := ord_mono hD (pow_ne_zero 2 hL) (coarse u w) p
  rw [Nat.factorization_mul hD (pow_ne_zero 2 (hP u)), Nat.factorization_mul hB (hP (u/3)),
    Nat.factorization_mul (pow_ne_zero 2 hL) (hP (u/2))]
  simp only [Nat.factorization_pow,
    add_apply, smul_apply, smul_eq_mul, ord_primorial _ hp] at mono ⊢
  have small := ord_mono (hP u) hL (Nat.primorial_dvd_lcmUpto u) p
  rw [ord_primorial u hp] at small
  by_cases h3 : u < 3*p
  · by_cases h2 : u < 2*p
    · have := Nat.factorization_eq_zero_of_not_dvd (big h hp h2)
      split_ifs at * <;> omega
    · have hm := medium h hp (by omega) h3
      have eq : J u w = (p * J u w) / (p:ℚ) := by
        have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp
      have hd : (J u w).den ∣ (p * J u w).den * p := by
        conv_lhs => rw [eq]
        rw [div_eq_mul_inv]
        simpa [Rat.den_inv, hp.ne_zero] using Rat.mul_den_dvd (p * J u w) ((p:ℚ)⁻¹)
      have b := ord_mono hD (mul_ne_zero (Rat.den_ne_zero _) hp.ne_zero) hd p
      rw [Nat.factorization_mul (Rat.den_ne_zero _) hp.ne_zero, add_apply,
          Nat.factorization_eq_zero_of_not_dvd hm, hp.factorization_self] at b
      split_ifs at * <;> omega
  · split_ifs at * <;> omega

end
end Moments
