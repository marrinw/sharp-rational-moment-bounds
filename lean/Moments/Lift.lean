module
public import Moments.Large
@[expose] public section

open Finset
namespace Moments.Grid
noncomputable section

lemma local_div_int {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : Local p ((a:ℚ)/p)) : (p:ℤ) ∣ a := by
  let x := (a:ℚ)/p
  have he : a*x.den = x.num*(p:ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ← Rat.mul_den_eq_num,mul_right_comm x]
    unfold x
    rw [div_mul_cancel₀ _ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)]
  have hd : (p:ℤ) ∣ a*x.den := by rw [he];exact dvd_mul_left _ _
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_right
    (fun e => ha (Int.natCast_dvd_natCast.mp e))

lemma not_square_local {p : ℕ} (hp : p.Prime) (x : ℚ) (h : ¬p^2 ∣ x.den) :
    Local p ((p:ℚ)*x) := by
  by_cases hd : p ∣ x.den
  · obtain ⟨b,hb⟩ := hd
    have hnb : ¬p ∣ b := fun e => h (by rw [hb,sq];exact mul_dvd_mul dvd_rfl e)
    have he : x = (x.num:ℚ)/x.den :=
      (eq_div_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mpr (Rat.mul_den_eq_num x)
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    conv => arg 2;rhs;rw [he,hb,Nat.cast_mul]
    rw [← mul_div_assoc,mul_div_mul_left _ _ hp0]
    exact local_quot _ hnb
  exact local_prod hp (by simp [Local,hp.not_dvd_one]) hd

lemma square_of_local {u p D : ℕ} {w W : Vec} (hp : p.Prime) (hu : u < p^2)
    (hD : ¬p ∣ D) (hj : ¬ p ∣ ((p:ℚ)^2*J u w).num.natAbs)
    (hv : ∀ v, p ∣ v → (p:ℤ) ∣ W v - (D:ℤ)*w v) :
    p^2 ∣ (J u W).den := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hloc : Local p ((p:ℚ)*(J u W - D*J u w)) := by
    rw [J,J,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
    apply local_sum hp
    intro v hv'
    rw [← mul_div_assoc,← sub_div,← Int.cast_natCast D,← Int.cast_mul,← Int.cast_sub]
    by_cases h : p ∣ v
    · obtain ⟨a,ha⟩ := hv v h
      obtain ⟨b,rfl⟩ := h
      have hnb : ¬p ∣ b := by
        intro he
        have hle : p^2 ≤ p*b := Nat.le_of_dvd (mem_Icc.mp hv').1
          (by rw [sq];exact mul_dvd_mul dvd_rfl he)
        exact hu.not_ge (hle.trans (mem_Icc.mp hv').2)
      rw [ha,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_pow,← mul_div_assoc,
        ← mul_assoc,← sq,mul_div_mul_left _ _ (pow_ne_zero 2 hp0)]
      exact local_J hp hnb _
    exact local_prod hp (by simp [Local,hp.not_dvd_one]) (local_J hp h _)
  by_contra h
  have hs := local_sub hp (not_square_local hp _ h) hloc
  let x := (p:ℚ)^2*J u w
  have he : Local p ((((D:ℤ)*x.num:ℤ):ℚ)/p) := by
    convert local_prod hp hs (show Local p (x.den:ℚ) by simp [Local,hp.not_dvd_one]) using 1
    rw [Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num]
    unfold x
    field_simp
    ring
  have hd := Int.natAbs_dvd_natAbs.mpr (local_div_int hp he)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hd
  exact hj ((hp.dvd_mul.mp hd).resolve_left hD)

lemma plain_factor {m d : ℕ} (hd : d ≤ m) (f : ℚ → ℚ) :
    factor m (m+1) d f =
    (((-1:ℤ)^order m * ↑((m+1-d+order m).choose (order m)):ℤ):ℚ) *
      f d / (normal m d:ℚ) := by
  have hn : (↑(m+1:ℕ):ℚ)-d ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : m+1 ≠ d))
  rw [factor,kernel,Int.cast_mul,Int.cast_natCast,Nat.cast_sub (by omega)]
  simp only [div_eq_mul_inv,one_mul]
  field_simp

lemma factor_local {m p d : ℕ} {f : ℚ → ℚ} (hp : p.Prime) (hu : 2*m < p^2)
    (hd : d ≤ m) (hf : Local p (f d / (p:ℚ))) :
    Local p (factor m (m+1) d f) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [plain_factor hd,mul_div_assoc,show f d / (normal m d:ℚ) =
    f d / (p:ℚ) * ((p:ℚ)/normal m d) by field_simp]
  exact local_prod hp (local_int hp _) (local_prod hp hf (local_normal hp hu hd))

lemma Data.vanish {u m p : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hp : p.Prime) (h2 : 2 < p) (hs : ∀ i ≤ m, p ∣ i → S u i w = 0)
    {i : ℕ} (hi : i ≤ m) (h0 : p ∣ i) : f i = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he := h.eqn i hi
    rw [hs i hi h0] at he
    by_cases hz : i = 0
    · subst i
      simp only [Nat.cast_zero,zero_div] at he ⊢
      linarith
    rcases half_cases i with hg|hg
    · have hi' : (i:ℚ) = 2*↑(i/2:ℕ) := by linarith
      have hi2 : i = 2*(i/2) := by exact_mod_cast hi'
      rw [hi2] at h0
      rw [hg,ih (i/2) (by omega) (by omega) ((hp.dvd_mul.mp h0).resolve_left
        (Nat.not_dvd_of_pos_of_lt (by decide) h2))] at he
      linarith
    · rw [hg,h.free] at he
      linarith

lemma Data.divisible_sq {u m p : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hp : p.Prime) (h2 : 2 < p) (hs : ∀ i ≤ m, Local p (S u i w / (p:ℚ)^2))
    {i : ℕ} (hi : i ≤ m) : Local p (f i / (p:ℚ)^2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he := h.eqn i hi
    by_cases hz : i = 0
    · subst i
      simp only [Nat.cast_zero,zero_div] at he ⊢
      rw [show f 0 = 2*S u 0 w by linarith,mul_div_assoc]
      exact local_prod hp (by simp [Local,hp.not_dvd_one]) (hs 0 hi)
    rw [show f i = S u i w + f ((i:ℚ)/2)/2 by linarith,add_div]
    apply local_add hp (hs i hi)
    rcases half_cases i with hg|hg
    · rw [hg,div_right_comm,div_eq_mul_one_div]
      have hq : Local p ((1:ℚ)/2) := by
        simpa using local_quot 1 (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h2)
      exact local_prod hp (ih (i/2) (by omega) (by omega)) hq
    · rw [hg,h.free,zero_div,zero_div]
      simp [Local,hp.not_dvd_one]

/-- Both local lifts. For the second alternative divisibility by p² suffices
    with the integer-valued binomial columns. -/
theorem lift {u m p : ℕ} {w : Vec} (hp : p.Prime) (h2 : 2 < p)
    (hu : 2*(m+1+order m) ≤ u) (hbig : u < p^2)
    (hs : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0) (hq : Q u w = 0)
    (hl : ∀ r : ℕ, r.Prime → L u r w = 0) (hh : height u w ≤ 2^(5*u))
    (hj : ¬p ∣ ((p:ℚ)^2 * J u w).num.natAbs)
    (hm : (((∀ i ≤ m, p ∣ i → S u i w = 0) ∨ m < p) ∧ (∀ i ≤ m, Local p (S u i w / (p:ℚ)))) ∨
      (∀ i ≤ m, Local p (S u i w / (p:ℚ)^2))) :
    ∃ W, Admissible u m W ∧ Q u W = 0 ∧ height u W ≤ cap u ∧ p^2 ∣ (J u W).den := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu' : 2*m < p^2 := by omega
  obtain ⟨f,hf⟩ := data_exists u m w
  have hv (d : ℕ) (hd : d ≤ m) :
      Local p (f d / (p:ℚ)) ∧ (p ∣ d → Local p (f d / (p:ℚ)^2) ∨ m < p) := by
    rcases hm with ⟨ha,hb⟩|ha
    · constructor
      · by_cases he : d = 0
        · subst d
          have he := hf.eqn 0 hd
          simp only [Nat.cast_zero,zero_div] at he ⊢
          rw [show f 0 = 2*S u 0 w by linarith,mul_div_assoc]
          exact local_prod hp (by simp [Local,hp.not_dvd_one]) (hb 0 hd)
        exact hf.divisible hp h2 (fun i hi _ => hb i hi) hd (by omega)
      · intro e
        rcases ha with ha|ha
        · left
          rw [hf.vanish hp h2 ha hd e,zero_div];simp [Local,hp.not_dvd_one]
        exact Or.inr ha
    · have he := hf.divisible_sq hp h2 ha hd
      refine ⟨?_,fun _ => Or.inl he⟩
      rw [show f d/(p:ℚ) = f d/(p:ℚ)^2 * p by field_simp]
      exact local_prod hp he (by simp [Local,hp.not_dvd_one])
  have hD := local_clearing (m:=m) (q:=m+1) (f:=f) hp
    (fun d hd => factor_local hp hu' hd (hv d hd).1)
  obtain ⟨W,ha,hQ,hH,_,z,b,hb,he⟩ := correct hf hs hl hh (Nat.lt_succ_self m) (by omega) hu
  refine ⟨W,ha,by rw [hQ,hq,mul_zero],hH,square_of_local hp hbig hD hj ?_⟩
  intro v hdiv
  rw [he,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro d hd
  have hd' := Nat.le_of_lt_succ (mem_range.mp hd)
  by_cases hdv : p ∣ d
  · apply dvd_mul_of_dvd_right
    apply local_div_int hp
    rw [(hb d hd).2,mul_div_assoc]
    apply local_prod hp (by simp [Local,hp.not_dvd_one])
    rcases (hv d hd').2 hdv with hs'|hm'
    · have ht := factor_local (f:=fun x => f x / (p:ℚ)) hp hu' hd' (by
        rw [div_div,← sq]
        exact hs')
      rw [plain_factor hd'] at ht ⊢
      convert ht using 1
      ring
    · have h0 : d = 0 := by
        by_contra hn
        exact (hd'.trans_lt hm').not_ge (Nat.le_of_dvd (by omega) hdv)
      subst d
      rw [plain_factor hd',div_right_comm,mul_div_assoc,div_eq_mul_one_div]
      exact local_prod hp (local_prod hp (local_int hp _) (hv 0 hd').1)
        (local_normal_zero hp hm')
  exact dvd_mul_of_dvd_left ((hb d hd).1.multiples rfl p hp h2 hdv v hdiv) _

theorem scaled_level :
    ∃ N : ℕ, ∀ n p : ℕ, 3 ≤ n → p.Prime → N < p → p ≤ 6*n → 32*n < p^2 →
      Short.bound (6*n/p) * p ≤ 32*n →
      ∃ W, Admissible (32*n) (6*n) W ∧ Q (32*n) W = 0 ∧
        height (32*n) W ≤ cap (32*n) ∧ p^2 ∣ (J (32*n) W).den := by
  obtain ⟨N,hN⟩ := scaled_all
  refine ⟨max N 2,fun n p hn hp hN' hm hs hb => ?_⟩
  obtain ⟨w,h1,h2,h3,h4,h5,h6,_,h7⟩ :=
    hN p (6*n) (32*n) hp (by omega) hm (by rwa [← sq]) hb
  exact lift hp (by omega) (by unfold order;omega) hs h1 h2 h3 h4 h7 (Or.inl ⟨Or.inl h5,h6⟩)


end
end Moments.Grid
