module
public import Moments.Transport
@[expose] public section
open Finset
namespace Moments.Grid
noncomputable section

def cap (u : ℕ) : ℤ := (budget u:ℤ)*2^(20*u)

lemma cap_bound {u m : ℕ} {H D : ℤ} (hu : m < u) (h0 : 0 ≤ H) (hh : H ≤ 2^(5*u))
    (hd : D ≤ budget u) :
    D*H + ((m:ℤ)+1)*(2^(10*u)*((budget u:ℤ)*(2^(2*u)*(2*H)))) ≤ cap u := by
  have hb : (m:ℤ)+1 ≤ 2^u := by
    exact_mod_cast (show m+1 ≤ 2^u by have := Nat.lt_two_pow_self (n:=u);omega)
  have h1 : D*H ≤ (budget u:ℤ)*2^(19*u) := by
    exact mul_le_mul hd (hh.trans (pow_le_pow_right₀ (by decide) (by omega))) h0 (by positivity)
  have h2 : ((m:ℤ)+1)*(2^(10*u)*((budget u:ℤ)*(2^(2*u)*(2*H)))) ≤
      (budget u:ℤ)*2^(19*u) := by
    calc
      _ ≤ (2:ℤ)^u*(2^(10*u)*((budget u:ℤ)*(2^(2*u)*(2*2^(5*u)))) ) := by gcongr
      _ = (budget u:ℤ)*2^(u+10*u+2*u+(5*u+1)) := by rw [pow_add,pow_add,pow_add,pow_succ];ring
      _ ≤ _ := by gcongr <;> omega
  apply (add_le_add h1 h2).trans
  rw [← mul_add,← two_mul,← pow_succ']
  unfold cap
  gcongr <;> omega

lemma correction_rows {u m q : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    {z : ℕ → ℤ} (hz : ∀ d ∈ range (m+1),
      diagonal m d q * (z d:ℚ) = clearing m q f * f d)
    {b : ℕ → Vec} (hb : ∀ d ∈ range (m+1), Column u m d q (b d))
    {i : ℕ} (hi : i ≤ m) :
    S u i (mix (range (m+1)) z b) = -(clearing m q f:ℚ) * S u i w := by
  have he : S u i (mix (range (m+1)) z b) =
      ∑ d ∈ range (m+1), S u i (b d) * (z d:ℚ) := by
    simp only [S,div_eq_mul_inv]
    exact weighted_mix ..
  rw [he,← h.eqn i hi]
  calc
    _ = (∑ d ∈ range (m+1), (if (i:ℚ)/2 = d then diagonal m d q else 0)*(z d:ℚ))/2 -
        (∑ d ∈ range (m+1), (if (i:ℚ) = d then diagonal m d q else 0)*(z d:ℚ)) := by
      rw [sum_div,← sum_sub_distrib]
      apply sum_congr rfl
      intro d hd
      rw [(hb d hd).moments i hi,sub_mul,div_mul_eq_mul_div]
    _ = _ := by
      rw [reconstruct h hz (nodes_half hi),reconstruct h hz (nodes_int hi)]
      ring

/-- Integer correction with simultaneous control of height, mass and
    the entries above a prime with at most one multiple among the poles. -/
theorem correct {u m q : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hs : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0)
    (hl : ∀ p : ℕ, p.Prime → L u p w = 0) (hh : height u w ≤ 2^(5*u))
    (hq : m < q) (hq' : q ≤ u) (hu : 2*(m+1+order m) ≤ u) :
    ∃ W, Admissible u m W ∧ Q u W = clearing m q f * Q u w ∧ height u W ≤ cap u ∧
      (∀ p : ℕ, p.Prime → 2 < p → (∀ t, m < t → t ≤ m+1+order m → p ∣ t → t=q) →
        ∀ v, p ∣ v → W v = clearing m q f * w v) ∧
      ∃ (z : ℕ → ℤ) (b : ℕ → Vec),
        (∀ d ∈ range (m+1), Column u m d q (b d) ∧
          (z d:ℚ) = clearing m q f * factor m q d f) ∧
        ∀ v, W v = (clearing m q f:ℤ)*w v + mix (range (m+1)) z b v := by
  obtain ⟨hD,z,hz⟩ := h.clear hs hq hq' hu
  have ex (d : ℕ) : ∃ v, d ∈ range (m+1) → Column u m d q v := by
    by_cases hd : d ≤ m
    · obtain ⟨v,hv⟩ := column hd hq' hu
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => (hd (Nat.le_of_lt_succ (mem_range.mp h))).elim⟩
  choose b hb using ex
  let D := clearing m q f
  let y := mix (range (m+1)) z b
  let W := fun v => (D:ℤ)*w v + y v
  refine ⟨W,⟨?_,?_,?_⟩,?_,?_,?_,z,b,fun d hd => ⟨hb d hd,(hz d hd).2.1⟩,fun _ => rfl⟩
  · intro v hv hm
    unfold W y mix
    rw [hs v hv hm,mul_zero,zero_add]
    exact sum_eq_zero fun d hd => by rw [(hb d hd).support _ hm,zero_mul]
  · intro i hi
    have he : S u i W = (D:ℚ)*S u i w + S u i y := by
      simp only [S,W,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,
        sum_add_distrib,Finset.mul_sum,mul_div_assoc]
    rw [he,correction_rows h (fun d hd => (hz d hd).1) hb hi]
    unfold D
    ring
  · intro p hp
    have he : L u p W = (D:ℚ)*L u p w + L u p y := by
      simp only [L,W,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,
        sum_add_distrib,Finset.mul_sum,mul_assoc]
    rw [he,hl p hp,mul_zero,zero_add]
    unfold L y
    rw [weighted_mix]
    exact sum_eq_zero fun d hd => mul_eq_zero_of_left ((hb d hd).logs p) _
  · have he : Q u W = (D:ℤ)*Q u w + Q u y := by simp [Q,W,sum_add_distrib,Finset.mul_sum]
    have hy : Q u y = 0 := by
      rw [Q_mix]
      exact sum_eq_zero fun d hd => by rw [(hb d hd).mass,zero_mul]
    rw [he,hy,add_zero]
  · have h0 : 0 ≤ height u w := sum_nonneg fun _ _ => abs_nonneg _
    have hy := mix_height (fun d hd => (hb d hd).bound)
      (fun d hd => (hz d hd).2.2) (by positivity)
    rw [card_range,Nat.cast_add,Nat.cast_one] at hy
    refine le_trans ?_ (cap_bound (hq.trans_le hq') h0 hh (by exact_mod_cast hD : (D:ℤ) ≤ budget u))
    apply le_trans _ (add_le_add (le_refl _) hy)
    unfold height W
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    apply (abs_add_le _ _).trans
    rw [abs_mul,Nat.abs_cast]
  · intro p hp he ht v hv
    unfold W y mix
    rw [sum_eq_zero (fun d hd => by rw [(hb d hd).avoid p hp he ht v hv,zero_mul]),add_zero]

end
end Moments.Grid
