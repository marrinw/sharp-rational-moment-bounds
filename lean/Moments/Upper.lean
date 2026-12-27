module
public import Moments.Lift
public import Moments.Cycles
@[expose] public section
open Filter Topology Real Finset
namespace Moments
noncomputable section
open Grid Cycles

/-- Section 6 contains precisely the six short ranges left by rescaling. -/
def six (a B : ℕ) : Prop := (a = 1 ∧ 5 ≤ B ∧ B ≤ 8) ∨ (a = 2 ∧ 10 ≤ B ∧ B ≤ 11)

lemma scaled_or_six {n p : ℕ} (hp : 0 < p) (hm : p ≤ 6*n) :
    Short.bound (6*n/p)*p ≤ 32*n ∨ six (6*n/p) (32*n/p) := by
  have ha : 1 ≤ 6*n/p := Nat.div_pos hm hp
  have hb : (16*(6*n/p))/3 ≤ 32*n/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have h1 := Nat.mul_le_mul_right p (Nat.div_mul_le_self (16*(6*n/p)) 3)
    have h2 := Nat.div_mul_le_self (6*n) p
    rw [mul_assoc, mul_comm 3,← mul_assoc,mul_assoc 16] at h1
    omega
  rw [← Nat.le_div_iff_mul_le hp]
  unfold Short.bound six
  split_ifs <;> omega

def squareWitness (n p : ℕ) : Prop :=
  ∃ w, Admissible (32*n) (6*n) w ∧ Q (32*n) w = 0 ∧
    height (32*n) w ≤ cap (32*n) ∧ p^2 ∣ (J (32*n) w).den

/-- The paired-node construction is only needed for primes with room. -/
def middleInput (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 6*n < p → p ≤ 32*n/3 → Room (6*n) p → squareWitness n p

/-- Only approximate moment conditions are needed in the six ranges.
    All exact interpolation and denominator arguments are supplied by Grid.lift. -/
def sixInput (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 6*n → 32*n < p^2 → six (6*n/p) (32*n/p) →
  ∃ w : Vec, (∀ v ∈ Icc 1 (32*n), v ≤ 6*n → w v = 0) ∧ Q (32*n) w = 0 ∧
    (∀ r : ℕ, r.Prime → L (32*n) r w = 0) ∧ height (32*n) w ≤ 2^(5*(32*n)) ∧
    ¬p ∣ ((p:ℚ)^2 * J (32*n) w).num.natAbs ∧
    ∀ i ≤ 6*n, Local p (S (32*n) i w / (p:ℚ)^2)

theorem upper_tasks :
    ∀ᶠ n : ℕ in atTop, middleInput n → sixInput n →
      LocalTasks (32*n) (6*n) (cutoff n) (cap (32*n)) := by
  obtain ⟨N,hN⟩ := scaled_level
  filter_upwards [eventually_ge_atTop 3,cutoff_top.eventually (eventually_ge_atTop N)]
    with n hn hcut
  intro mid rest
  refine ⟨?_,positive_level n hn,?_,?_⟩
  · apply le_trans _ (cap_lower _)
    exact_mod_cast (show 32*n+1 ≤ 2^(5*(32*n)) by
      have := Nat.lt_two_pow_self (n:=5*(32*n));omega)
  · obtain ⟨w,ha,hq,hh,ht⟩ := seed_level n hn
    exact ⟨w,ha,hq,hh.trans (cap_lower _),ht⟩
  intro p hp hu hk hr
  by_cases hl : p ≤ 32*n/3
  · rw [ite_eq_left hl]
    rcases hr with hm|hm
    · have hsq : 32*n < p^2 := by
        rw [sq]
        exact Nat.sqrt_lt.mp (lt_of_le_of_lt (le_max_left _ _) hk)
      rcases scaled_or_six hp.pos hm with hb|hb
      · exact hN n p hn hp (lt_of_le_of_lt hcut hk) hm hsq hb
      obtain ⟨w,hs,hq,hlog,hh,hj,hg⟩ := rest p hp hm hsq hb
      have hp2 : 2 < p := by nlinarith
      exact Grid.lift hp hp2 (by unfold Grid.order;omega) hsq hs hq hlog hh hj (Or.inr hg)
    exact mid p hp (by omega) hl (cutoff_room hm hl)
  rw [ite_eq_right hl,pow_one]
  exact large_level hn hp (by omega) hu

/-- The upper bound with an explicit exponential constant. The two remaining
    hypotheses concern only the middle interval and the six local systems. -/
theorem sharp_from_two_ranges (mid : ∀ᶠ n : ℕ in atTop, middleInput n)
    (rest : ∀ᶠ n : ℕ in atTop, sixInput n) :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp (406 * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 32*n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn using by omega
  rw [show (406:ℝ) = 14 * max (29:ℝ) 4 by norm_num]
  apply sharp_from_tasks cutoff_top cutoff_limit
  filter_upwards [mid,rest,upper_tasks,ht.eventually cap_exp] with n hm hr hu he
  exact ⟨_,hu hm hr,he⟩

end
end Moments
