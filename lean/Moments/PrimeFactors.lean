module
public import Moments.Correction
public import Moments.Obstruction
public import Mathlib.Data.Nat.Choose.Dvd
@[expose] public section

open Finset
namespace Moments.Grid
noncomputable section

lemma local_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : Local p x) (hy : Local p y) :
    Local p (x+y) := fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy

lemma local_int {p : ℕ} (hp : p.Prime) (z : ℤ) : Local p z := by simp [Local,hp.not_dvd_one]

lemma local_rat {p : ℕ} (z b : ℤ) (hb : ¬(p:ℤ) ∣ b) : Local p ((z:ℚ)/b) := by
  intro h
  have e := Rat.den_dvd z b
  rw [Rat.divInt_eq_div] at e
  exact hb ((Int.natCast_dvd_natCast.mpr h).trans e)

lemma local_normal {m p d : ℕ} (hp : p.Prime) (hm : 2*m < p^2) (hd : d ≤ m) :
    Local p ((p:ℚ)/(normal m d:ℚ)) := by
  by_cases h : (p:ℤ) ∣ normal m d
  · obtain ⟨b,hb⟩ := h
    have hn : ¬ (p:ℤ) ∣ b := by
      intro hv
      have hdv : p^2 ∣ (2*m).lcmUpto := by
        apply Int.natCast_dvd_natCast.mp
        rw [Nat.cast_pow,sq]
        exact dvd_trans (mul_dvd_mul dvd_rfl hv) (by rw [← hb];exact normal_dvd hd)
      have he := ord_mono (pow_ne_zero _ hp.ne_zero) (Nat.lcmUpto_ne_zero _) hdv p
      rw [Nat.factorization_pow,smul_apply,smul_eq_mul,hp.factorization_self,mul_one,
        Nat.factorization_lcmUpto _ hp] at he
      by_cases hm0 : 2*m = 0
      · simp [hm0] at he
      exact (Nat.log_lt_of_lt_pow hm0 hm).not_ge he
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hb,Int.cast_mul,Int.cast_natCast,show (p:ℚ)/((p:ℚ)*b) = ((1:ℤ):ℚ)/b by
      rw [Int.cast_one,← mul_div_mul_left 1 (b:ℚ) hp0,mul_one]]
    exact local_rat _ _ hn
  · simpa using local_rat p _ h

lemma local_normal_zero {m p : ℕ} (hp : p.Prime) (hm : m < p) :
    Local p (1/(normal m 0:ℚ)) := by
  have hnd : ¬ (p:ℤ) ∣ normal m 0 := by
    intro ht
    have hh := (Int.natAbs_dvd_natAbs.mpr ht)
    simp only [normal,mul_zero,Nat.zero_le,↓reduceIte,tsub_zero,Int.natAbs_natCast,
      Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul] at hh
    have hdiv := hh.trans (Chebyshev.choose_dvd_lcmUpto (show m-m/2 ≤ m by omega))
    have hle := Nat.le_of_mem_primesLE (n:=m) (p:=p) (by
      rw [← Nat.primeFactors_lcmUpto]
      exact Nat.mem_primeFactors.mpr ⟨hp,hdiv,Nat.lcmUpto_ne_zero _⟩)
    omega
  simpa using local_rat 1 _ hnd

lemma Data.divisible {u m p : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hp : p.Prime) (h2 : 2 < p) (hs : ∀ i ≤ m, 0 < i → Local p (S u i w / (p:ℚ)))
    {i : ℕ} (hi : i ≤ m) (h0 : 0 < i) : Local p (f i / (p:ℚ)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he := h.eqn i hi
    rw [show f i = S u i w + f ((i:ℚ)/2)/2 by linarith,add_div]
    apply local_add hp (hs i hi h0)
    rcases half_cases i with hg|hg
    · have hi' : (i:ℚ) = 2*↑(i/2:ℕ) := by linarith
      have : i = 2*(i/2) := by exact_mod_cast hi'
      rw [hg,div_right_comm,div_eq_mul_one_div]
      have hq : Local p ((1:ℚ)/2) := by
        simpa using local_quot 1 (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h2)
      exact local_prod hp (ih (i/2) (by omega) (by omega) (by omega)) hq
    · rw [hg,h.free,zero_div,zero_div]
      simp [Local,hp.not_dvd_one]

lemma local_clearing {m q p : ℕ} {f : ℚ → ℚ} (hp : p.Prime)
    (h : ∀ d ≤ m, Local p (factor m q d f)) : ¬ p ∣ clearing m q f := by
  intro ht
  have hg (s : Finset ℕ) (hs : ∀ d ∈ s, d ≤ m) : ¬ p ∣ ∏ d ∈ s, (factor m q d f).den := by
    induction s using Finset.induction_on with
    | empty => simpa using hp.not_dvd_one
    | @insert a s ha ih =>
      rw [prod_insert ha]
      exact hp.not_dvd_mul (h a (hs a (by simp))) (ih fun d hd => hs d (mem_insert_of_mem hd))
  exact hg (range (m+1)) (fun _ hd => Nat.le_of_lt_succ (mem_range.mp hd))
    (ht.trans (lcm_dvd fun _ hd => Finset.dvd_prod_of_mem _ hd))

/-- For a prime above the order, at most one pole is exceptional.
    At node zero the binomial coefficient of the kernel cancels that pole. -/
lemma Data.coprime {u m q p : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hp : p.Prime) (h2 : 2 < p) (hr : order m < p)
    (hq : m < q) (hl : q ≤ p) (hq' : q ≤ m+1+order m)
    (hs0 : Local p (S u 0 w)) (hs : ∀ i ≤ m, 0 < i → Local p (S u i w / (p:ℚ))) :
    ¬ p ∣ clearing m q f := by
  have hm : m+1 < p := by unfold order at hr;omega
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply local_clearing hp
  intro d hd
  by_cases hz : d = 0
  · subst d
    have hf : Local p (f 0) := by
      have he := h.eqn 0 hd
      simp only [Nat.cast_zero,zero_div] at he
      rw [show f 0 = 2*S u 0 w by linarith]
      exact local_prod hp (by simp [Local,hp.not_dvd_one]) hs0
    have hn : Local p (1/(normal m 0:ℚ)) := by
      exact local_normal_zero hp (by omega)
    have hk : Local p ((kernel (order m) (m+1):ℚ)/q) := by
      rcases hl.eq_or_lt with e|he
      · subst q
        have hdiv : (p:ℤ) ∣ kernel (order m) (m+1) := by
          apply dvd_mul_of_dvd_left
          apply dvd_mul_of_dvd_right
          exact Int.natCast_dvd_natCast.mpr (hp.dvd_choose hr (by omega) hq')
        obtain ⟨z,hz⟩ := hdiv
        rw [hz,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ hp0]
        exact local_int hp _
      exact local_quot _ (Nat.not_dvd_of_pos_of_lt (by omega) he)
    rw [factor,Nat.cast_zero,sub_zero,tsub_zero,mul_right_comm _ (f 0),mul_one_div (kernel (order m) (m+1):ℚ)]
    exact local_prod hp (local_prod hp hk hf) hn
  · have hq0 : Local p (1/((q:ℚ)-d)) := by
      rw [← Nat.cast_sub (by omega : d ≤ q)]
      simpa using local_quot 1 (Nat.not_dvd_of_pos_of_lt (by omega : 0 < q-d) (by omega : q-d < p))
    have he := local_prod hp (h.divisible hp h2 hs hd (by omega)) (local_normal hp (by nlinarith [hp.two_le]) hd)
    rw [factor,show (kernel (order m) (m+1-d):ℚ)*f d*(1/((q:ℚ)-d))*(1/(normal m d:ℚ)) =
      (kernel (order m) (m+1-d):ℚ)*(f d/(p:ℚ)*((p:ℚ)/normal m d))*(1/((q:ℚ)-d)) by
        simp only [div_eq_mul_inv];field_simp]
    exact local_prod hp (local_prod hp (local_int hp _) he) hq0


end
end Moments.Grid
