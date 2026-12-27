module
public import Moments.Denominator
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

open Finset
namespace Moments
noncomputable section

def mix (s : Finset ℕ) (c : ℕ → ℤ) (w : ℕ → Vec) : Vec :=
  fun v => ∑ i ∈ s, w i v * c i

lemma weighted_mix (u : ℕ) (s : Finset ℕ) (c : ℕ → ℤ) (w : ℕ → Vec) (f : ℕ → ℚ) :
    (∑ v ∈ Icc 1 u, (mix s c w v : ℚ) * f v) =
      ∑ i ∈ s, (∑ v ∈ Icc 1 u, (w i v : ℚ) * f v) * c i := by
  simp only [mix, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

theorem mix_closed {u m : ℕ} {s : Finset ℕ} {w : ℕ → Vec}
    (h : ∀ i ∈ s, Admissible u m (w i)) (c : ℕ → ℤ) : Admissible u m (mix s c w) where
  support v hv hm := sum_eq_zero fun i hi => by rw [(h i hi).support v hv hm, zero_mul]
  moments j hj := by
    simp only [S, div_eq_mul_inv]
    rw [weighted_mix]
    apply sum_eq_zero
    intro i hi
    rw [show (∑ v ∈ Icc 1 u, (w i v : ℚ) * ((v:ℚ)-j)⁻¹) = 0 by
      simpa [S, div_eq_mul_inv] using (h i hi).moments j hj, zero_mul]
  logs p hp := by
    unfold L
    rw [weighted_mix]
    exact sum_eq_zero fun i hi => mul_eq_zero_of_left ((h i hi).logs p hp) _

lemma Q_mix (u : ℕ) (s : Finset ℕ) (c : ℕ → ℤ) (w : ℕ → Vec) :
    Q u (mix s c w) = ∑ i ∈ s, Q u (w i) * c i := by
  simp only [Q, mix, Finset.sum_mul]
  rw [sum_comm]

lemma J_mix (u : ℕ) (s : Finset ℕ) (c : ℕ → ℤ) (w : ℕ → Vec) :
    J u (mix s c w) = ∑ i ∈ s, J u (w i) * c i := by
  simp only [J, div_eq_mul_inv]
  exact weighted_mix u s c w (fun v => ((v:ℚ)^2)⁻¹)

lemma mix_height {u : ℕ} {s : Finset ℕ} {w : ℕ → Vec} {H M : ℤ} {c : ℕ → ℤ}
    (hw : ∀ i ∈ s, height u (w i) ≤ H) (hc : ∀ i ∈ s, |c i| ≤ M) (_hM : 0 ≤ M) :
    height u (mix s c w) ≤ s.card * (H*M) := by
  unfold height mix
  refine le_trans (Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm]
  simp only [abs_mul, ← Finset.sum_mul]
  refine le_trans (b := ∑ _i ∈ s, H*M) (Finset.sum_le_sum fun i hi => ?_) (by simp)
  exact mul_le_mul (hw i hi) (hc i hi) (abs_nonneg _) (le_trans
    (show 0 ≤ height u (w i) from Finset.sum_nonneg fun _ _ => abs_nonneg _) (hw i hi))

def cost (r : ℕ) (M : ℤ) : ℤ := M + (M + r * (M*M))

/-- Reducing every coefficient modulo a single nonzero entry prevents
    exponential dependence on the number of Euclidean algorithms. -/
theorem bounded_bezout {s : Finset ℕ} {a : ℕ → ℤ} {k : ℕ} {M : ℤ}
    (hk : k ∈ s) (hne : a k ≠ 0) (ha : ∀ i ∈ s, |a i| ≤ M) :
    ∃ c : ℕ → ℤ, (∑ i ∈ s, a i * c i) = s.gcd a ∧
        ∀ i ∈ s, |c i| ≤ cost s.card M := by
  obtain ⟨b,hb⟩ := s.gcd_eq_sum_mul a
  let r := fun i => b i % a k
  have hM := le_trans (abs_nonneg _) (ha k hk)
  have hr (i : ℕ) : |r i| ≤ M := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hne)]
    exact (Int.emod_lt_abs _ hne).le.trans (ha k hk)
  have hg : |s.gcd a| ≤ M :=
    (Int.le_of_dvd (abs_pos.mpr hne) ((abs_dvd_abs _ _).mpr (Finset.gcd_dvd hk))).trans (ha k hk)
  have hsum : |∑ i ∈ s, a i * r i| ≤ s.card * (M*M) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (b := ∑ _i ∈ s, M*M) (Finset.sum_le_sum fun i hi => ?_) (by simp)
    rw [abs_mul]
    exact mul_le_mul (ha i hi) (hr i) (abs_nonneg _) hM
  have hq : a k ∣ s.gcd a - ∑ i ∈ s, a i * r i := by
    rw [hb, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (by
      unfold r
      rw [Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _) _
  obtain ⟨q,he⟩ := hq
  have hqb : |q| ≤ M + s.card * (M*M) := by
    calc
      _ ≤ |a k * q| := by rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _)
                              (Int.add_one_le_of_lt (abs_pos.mpr hne))
      _ ≤ _ := by rw [← he]; exact (abs_sub _ _).trans (add_le_add hg hsum)
  refine ⟨fun i => r i + if i = k then q else 0, ?_, ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', hk, ↓reduceIte]
    linarith
  · intro i _
    apply (abs_add_le _ _).trans
    apply add_le_add (hr i)
    split
    · exact hqb
    · exact (by rw [abs_zero]; exact (abs_nonneg _).trans hqb)

theorem assemble {u m k : ℕ} {s : Finset ℕ} {a : ℕ → ℤ} {w : ℕ → Vec} {B H M : ℤ}
    (hk : k ∈ s) (hne : a k ≠ 0) (ha : ∀ i ∈ s, |a i| ≤ M)
    (had : ∀ i ∈ s, Admissible u m (w i)) (hmass : ∀ i ∈ s, Q u (w i) = 0)
    (hw : ∀ i ∈ s, height u (w i) ≤ H)
    (hJ : ∀ i ∈ s, (B:ℚ) * J u (w i) = (a i:ℚ)) :
    ∃ v, Admissible u m v ∧ Q u v = 0 ∧ (B:ℚ) * J u v = ((s.gcd a : ℤ):ℚ) ∧
      height u v ≤ s.card * (H * cost s.card M) := by
  obtain ⟨c,hc,hcm⟩ := bounded_bezout hk hne ha
  refine ⟨mix s c w, mix_closed had c, ?_, ?_, mix_height hw hcm ((abs_nonneg _).trans (hcm k hk))⟩
  · rw [Q_mix]
    exact sum_eq_zero fun i hi => by rw [hmass i hi, zero_mul]
  · rw [J_mix, Finset.mul_sum, ← hc, Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc, hJ i hi, Int.cast_mul]

/-- Adding a positive-mass vector while preserving the prescribed moment. -/
theorem anchor {u m : ℕ} {a b A B : ℤ} {v w : Vec}
    (hv : Admissible u m v) (hw : Admissible u m w)
    (hz : Q u v = 0) (hp : 0 < Q u w) (hA : 0 < A) (hb : 0 < b)
    (hj : (B:ℚ)*J u v = A) (hk : (b:ℚ)*J u w = a) :
    ∃ t, Admissible u m t ∧ Q u t = A*b*Q u w ∧ 0 < Q u t ∧ J u t = J u v ∧
      height u t ≤ |A*b| * height u w + |1-a*B| * height u v := by
  let t : Vec := fun i => A*b*w i + (1-a*B)*v i
  have lin (f : ℕ → ℚ) :
      (∑ i ∈ Icc 1 u, (t i:ℚ)*f i) =
        A*(b:ℚ)*(∑ i ∈ Icc 1 u, (w i:ℚ)*f i) +
        (1-a*(B:ℚ))*(∑ i ∈ Icc 1 u, (v i:ℚ)*f i) := by
    simp only [t, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have ht : Q u t = A*b*Q u w := by
    simp only [Q,t,Finset.sum_add_distrib,← Finset.mul_sum]
    unfold Q at hz
    rw [hz,mul_zero,add_zero]
  refine ⟨t, ⟨?_,?_,?_⟩, ht, ht.symm ▸ mul_pos (mul_pos hA hb) hp, ?_, ?_⟩
  · intro i hi hil
    simp [t,hv.support i hi hil,hw.support i hi hil]
  · intro i hi
    have hl : S u i t = A*(b:ℚ)*S u i w + (1-a*(B:ℚ))*S u i v := by
      simpa only [S,div_eq_mul_inv] using lin (fun j => ((j:ℚ)-i)⁻¹)
    rw [hl, hw.moments i hi, hv.moments i hi]; ring
  · intro p hpr
    have hl : L u p t = A*(b:ℚ)*L u p w + (1-a*(B:ℚ))*L u p v :=
      lin (fun j => (j.factorization p:ℚ))
    rw [hl, hw.logs p hpr, hv.logs p hpr]; ring
  · have hl : J u t = A*(b:ℚ)*J u w + (1-a*(B:ℚ))*J u v := by
      simpa only [J,div_eq_mul_inv] using lin (fun j => ((j:ℚ)^2)⁻¹)
    rw [hl]
    linear_combination (A:ℚ)*hk - (a:ℚ)*hj
  · simp only [height,t, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    simpa only [abs_mul] using abs_add_le (A*b*w i) ((1-a*B)*v i)

end
end Moments
