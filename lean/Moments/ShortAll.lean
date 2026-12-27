module
public import Moments.Dyadic
public import Moments.Rescale

@[expose] public section
namespace Moments
noncomputable section
open Finset Grid

theorem seed_level (n : ℕ) (hn : 3 ≤ n) :
    ∃ w, Admissible (32*n) (6*n) w ∧ Q (32*n) w = 0 ∧
      height (32*n) w ≤ (2:ℤ)^(5*(32*n)) ∧
      ∃ t : ℤ, J (32*n) w * t = ((3 * ((32*n)/3).lcmUpto : ℕ):ℚ) := by
  have h : 2*(6*n+1+order (6*n)) ≤ 32*n := by unfold order;omega
  obtain ⟨ha,hq,hh⟩ := seed_ok h
  exact ⟨_,ha,hq,hh,seed_multiple h⟩

/-- Section 5, with one threshold for the finite cases and an explicit
    height bound for all the larger systems. -/
theorem short_all :
    ∃ N : ℕ, ∀ (a p : ℕ), p.Prime → N < p → 1 ≤ a → Short.bound a < p →
      ∃ z, Short.Solves a z ∧ height (Short.bound a) z ≤ max (N:ℤ) (2^(5*Short.bound a)) ∧
        Local p (J (Short.bound a) z) ∧ ¬ p ∣ (J (Short.bound a) z).num.natAbs := by
  obtain ⟨N,hN⟩ := uniform_short
  refine ⟨N,fun a p hp hn ha hl => ?_⟩
  by_cases hs : a ≤ 23
  · obtain ⟨z,hz,hh,ht⟩ := hN a ha hs
    exact ⟨z,hz,hh.trans (le_max_left _ _),ht p hn⟩
  have hu : 2*(a+1+order a) ≤ Short.bound a := by
    unfold order Short.bound
    split_ifs <;> omega
  obtain ⟨had,hq,hh⟩ := seed_ok hu
  obtain ⟨hd,hnum⟩ := seed_unit hu hp hl
  have hnz : J (Short.bound a) (seed a) ≠ 0 := by
    intro hz
    exact hnum (by simp [hz])
  exact ⟨_,⟨had,hq,hnz⟩,hh.trans (le_max_right _ _),hd,hnum⟩

/-- The unbounded rescaling family, before the interpolation lift. -/
theorem scaled_all :
    ∃ N : ℕ, ∀ (p m u : ℕ), p.Prime → N < p → p ≤ m → u < p*p →
      Short.bound (m/p) * p ≤ u →
      ∃ w, (∀ v ∈ Icc 1 u, v ≤ m → w v = 0) ∧ Q u w = 0 ∧
        (∀ q : ℕ, q.Prime → L u q w = 0) ∧ height u w ≤ (2:ℤ)^(5*u) ∧
        (∀ i ≤ m, p ∣ i → S u i w = 0) ∧ (∀ i ≤ m, Local p (S u i w / (p:ℚ))) ∧
        Local p ((p:ℚ)^2 * J u w) ∧ ¬ p ∣ ((p:ℚ)^2 * J u w).num.natAbs := by
  obtain ⟨N,hN⟩ := short_all
  refine ⟨N,fun p m u hp hn hm hsq hu => ?_⟩
  have h1 : 1 ≤ m/p := Nat.div_pos hm hp.pos
  have hl := lt_of_mul_lt_mul_right (hu.trans_lt hsq) (Nat.zero_le p)
  obtain ⟨z,⟨hz,hq,_⟩,hb,hj⟩ := hN _ p hp hn h1 hl
  obtain ⟨hs,hq',hlog,hh,he,hmo,hr⟩ := rescale_start hp hu hz hq
  have h2 : 1 ≤ Short.bound (m/p) := by unfold Short.bound;split_ifs <;> omega
  have hu' := (Nat.le_mul_of_pos_right _ hp.pos).trans hu
  have hp' := (Nat.le_mul_of_pos_left _ h2).trans hu
  have hle : max (N:ℤ) (2^(5*Short.bound (m/p))) ≤ (2:ℤ)^(5*u) := by
    apply max_le
    · exact_mod_cast (show N ≤ 2^(5*u) by have := Nat.lt_two_pow_self (n:=5*u);omega)
    · exact pow_le_pow_right₀ (by decide) (by omega)
  exact ⟨_,hs,hq',hlog,hh.trans (hb.trans hle),hmo,hr,by rw [he]; exact hj⟩

end
end Moments
