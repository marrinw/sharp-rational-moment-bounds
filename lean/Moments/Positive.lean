module
public import Moments.Correction
public import Moments.ShortAll
public import Moments.Omitted
@[expose] public section

open Finset Filter Topology Real
namespace Moments
noncomputable section
open Grid

lemma positive_start {u m b : ℕ} (hb : m < 2^b) (hu : 2*2^b ≤ u) :
    ∃ w, (∀ v ∈ Icc 1 u, v ≤ m → w v = 0) ∧
      (∀ p : ℕ, p.Prime → L u p w = 0) ∧ Q u w = 1 ∧ height u w ≤ 2^(5*u) := by
  let a := 2^b
  let w := fun v : ℕ => (if v = a then (b:ℤ)+1 else 0) - if v = 2*a then (b:ℤ) else 0
  have h1 : a ∈ Icc 1 u := mem_Icc.mpr ⟨by unfold a;omega,by unfold a;omega⟩
  have h2 : 2*a ∈ Icc 1 u := mem_Icc.mpr ⟨by unfold a;omega,hu⟩
  refine ⟨w,?_,?_,?_,?_⟩
  · intro v _ hv
    simp [w,a,show v ≠ 2^b by omega, show v ≠ 2*2^b by omega]
  · intro p _
    simp only [L,w,Int.cast_sub,Int.cast_ite,Int.cast_zero,sub_mul,ite_mul,
      zero_mul,sum_sub_distrib,sum_ite_eq',h1,h2,↓reduceIte]
    rw [Nat.factorization_mul (by decide) (show a ≠ 0 by unfold a;positivity),add_apply]
    unfold a
    rw [Nat.factorization_pow,smul_apply,smul_eq_mul]
    push_cast
    ring
  · simp [Q,w,sum_sub_distrib,h1,h2]
  · unfold height w
    apply (sum_le_sum fun _ _ => abs_sub _ _).trans
    simp only [apply_ite abs,abs_zero,sum_add_distrib,sum_ite_eq',h1,h2,↓reduceIte]
    have hle : b+1+b ≤ 2^(5*u) := by
      have := Nat.lt_two_pow_self (n:=b)
      have := Nat.lt_two_pow_self (n:=5*u)
      omega
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ b+1),Nat.abs_cast]
    exact_mod_cast hle

theorem positive_level (n : ℕ) (hn : 3 ≤ n) :
    ∃ w, Admissible (32*n) (6*n) w ∧ 0 < Q (32*n) w ∧ height (32*n) w ≤ cap (32*n) := by
  let b := Nat.log 2 (6*n) + 1
  have hb : 6*n < 2^b := Nat.lt_pow_succ_log_self (by decide) _
  have hu : 2*2^b ≤ 32*n := by
    unfold b
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : 6*n ≠ 0)
    omega
  obtain ⟨w,hs,hl,hq,hh⟩ := positive_start hb hu
  obtain ⟨f,hf⟩ := data_exists (32*n) (6*n) w
  obtain ⟨W,ha,hQ,hH,_⟩ := correct hf hs hl hh hb (by omega) (by unfold order;omega)
  exact ⟨W,ha,by rw [hQ,hq,mul_one];exact_mod_cast clearing_pos _ _ _,hH⟩

lemma cap_lower (u : ℕ) : (2:ℤ)^(5*u) ≤ cap u := by
  have h := Nat.lcmUpto_pos u
  have hb : (1:ℤ) ≤ (Grid.budget u:ℤ) := by
    exact_mod_cast (show 1 ≤ Grid.budget u from Nat.one_le_iff_ne_zero.mpr (by unfold Grid.budget;positivity))
  exact (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 5*u ≤ 20*u)).trans
    (le_mul_of_one_le_left (by positivity) hb)

lemma cap_exp : ∀ᶠ u : ℕ in atTop, (cap u:ℝ) ≤ exp (29*(u:ℝ)) := by
  filter_upwards [common_bound] with u hu
  have h : ((u.lcmUpto:ℝ)^2) ≤ exp (4*(u:ℝ)) := by
    push_cast at hu
    exact (le_max_right _ _).trans hu
  have h1 : (1:ℝ) ≤ u.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos u
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  unfold cap Grid.budget
  push_cast
  calc
    _ = (2:ℝ)^(21*u) * (u.lcmUpto:ℝ)^3 := by
      rw [show 21*u = u + 20*u by omega,pow_add];ring
    _ ≤ (exp 1)^(21*u) * (exp (4*(u:ℝ)))^2 := by
      apply mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 _) _ (by positivity) (by positivity)
      apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1 (by decide)
    _ = _ := by
      rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add];push_cast;ring_nf

end
end Moments
