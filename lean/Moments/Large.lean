module
public import Moments.PrimeFactors
public import Moments.Positive
@[expose] public section
open Finset
namespace Moments.Grid
noncomputable section

def pair (p t : ℕ) : Vec := fun v =>
  ((if v = 2*p then (p:ℤ) else 0) - if v = p then (p:ℤ) else 0) -
  ((if v = 2*t then (p:ℤ) else 0) - if v = t then (p:ℤ) else 0)

lemma pair_eval {p t u : ℕ} (ht : 0 < t) (hl : t < p) (hu : 2*p ≤ u) (g : ℕ → ℚ) :
    (∑ v ∈ Icc 1 u, (pair p t v:ℚ) * g v) =
      p*(g (2*p) - g p - (g (2*t) - g t)) := by
  have h (i : ℕ) (hi : 0 < i) (hi' : i ≤ p) : i ∈ Icc 1 u ∧ 2*i ∈ Icc 1 u := by
    simp only [mem_Icc];omega
  obtain ⟨h1,h2⟩ := h p (by omega) le_rfl
  obtain ⟨h3,h4⟩ := h t ht hl.le
  simp only [pair,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,
    sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',h1,h2,h3,h4,↓reduceIte]
  ring

lemma pair_height {p t u : ℕ} (ht : 0 < t) (hl : t < p) (hu : 2*p ≤ u) :
    height u (pair p t) ≤ 2^(5*u) := by
  have h (i : ℕ) (hi : 0 < i) (hi' : i ≤ p) : i ∈ Icc 1 u ∧ 2*i ∈ Icc 1 u := by
    simp only [mem_Icc];omega
  obtain ⟨h1,h2⟩ := h p (by omega) le_rfl
  obtain ⟨h3,h4⟩ := h t ht hl.le
  unfold height pair
  apply (sum_le_sum fun _ _ => (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))).trans
  simp only [apply_ite abs,abs_zero,Nat.abs_cast,sum_add_distrib,sum_ite_eq',h1,h2,h3,h4,↓reduceIte]
  exact_mod_cast (show p+p+(p+p) ≤ 2^(5*u) by have := Nat.lt_two_pow_self (n:=5*u);omega)

lemma pair_start {p t m u : ℕ} (hp : p.Prime) (h2 : 2 < p) (ht : m < t)
    (hl : t < p) (hz : p+m < 2*t) (hu : 2*p ≤ u) :
    (∀ v ∈ Icc 1 u, v ≤ m → pair p t v = 0) ∧
    (∀ q : ℕ, q.Prime → L u q (pair p t) = 0) ∧ Q u (pair p t) = 0 ∧
    Local p (S u 0 (pair p t)) ∧ (∀ i ≤ m, 0 < i → Local p (S u i (pair p t) / (p:ℚ))) := by
  have ht0 : 0 < t := by omega
  have he := pair_eval ht0 hl hu
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv (a i : ℕ) (ha : i < a) (hd : ¬p ∣ a-i) : Local p (((a:ℚ)-i)⁻¹) := by
    rw [← Nat.cast_sub ha.le,← one_div]
    simpa using local_quot 1 hd
  have hnd (a : ℕ) (ha : p < a) (h : a < 2*p) : ¬ p ∣ a := by
    rintro ⟨k,rfl⟩
    have : k < 2 := by nlinarith [hp.pos]
    interval_cases k <;> simp_all
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v _ hv
    simp [pair,show v ≠ 2*p by omega,show v ≠ p by omega,show v ≠ 2*t by omega,show v ≠ t by omega]
  · intro q _
    rw [L,he,Nat.factorization_mul (by decide) hp.ne_zero,Nat.factorization_mul (by decide) ht0.ne',
      add_apply,add_apply]
    push_cast
    ring
  · apply Int.cast_injective (α:=ℚ)
    simpa [Q] using he (fun _ => 1)
  · unfold S
    simp only [div_eq_mul_inv]
    rw [he,mul_sub,show (p:ℚ)*((((2*p:ℕ):ℚ)-↑(0:ℕ))⁻¹ - ((p:ℚ)-↑(0:ℕ))⁻¹) =
      ((-1:ℤ):ℚ)/↑(2:ℕ) by push_cast;field_simp;ring]
    exact local_sub hp (local_quot _ (Nat.not_dvd_of_pos_of_lt (by decide) h2))
      (local_prod hp (by simp [Local,hp.not_dvd_one]) (local_sub hp
        (hdiv _ _ (by omega) (hnd _ (by omega) (by omega)))
        (hdiv _ _ (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))))
  · intro i hi hi0
    unfold S
    simp only [div_eq_mul_inv]
    rw [he,← div_eq_mul_inv,mul_div_cancel_left₀ _ hp0]
    exact local_sub hp (local_sub hp (hdiv _ _ (by omega) (hnd _ (by omega) (by omega)))
      (hdiv _ _ (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))
      (local_sub hp (hdiv _ _ (by omega) (hnd _ (by omega) (by omega)))
        (hdiv _ _ (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))

lemma local_congr {u p D : ℕ} {W w : Vec} (hp : p.Prime)
    (h : ∀ v, p ∣ v → W v = (D:ℤ)*w v) : Local p (J u W - D*J u w) := by
  rw [J,J,Finset.mul_sum,← sum_sub_distrib]
  apply local_sum hp
  intro v _
  by_cases hv : p ∣ v
  · rw [h v hv,Int.cast_mul,Int.cast_natCast,mul_div_assoc,sub_self]
    simp [Local,hp.not_dvd_one]
  exact local_sub hp (local_J hp hv _) (local_prod hp (by simp [Local,hp.not_dvd_one])
    (local_J hp hv _))

lemma force_den {p a : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) :
    ¬ Local p ((a:ℚ)/p) := by
  intro h
  let x := (a:ℚ)/p
  have he : (a:ℤ)*x.den = x.num*(p:ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
      ← Rat.mul_den_eq_num,mul_right_comm x]
    unfold x
    rw [div_mul_cancel₀ _ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)]
  have hd : p ∣ a*x.den := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,he]
    exact dvd_mul_left _ _
  exact h ((hp.dvd_mul.mp hd).resolve_left ha)

lemma pair_den {u p t D : ℕ} {W : Vec} (hp : p.Prime) (h3 : 3 < p)
    (ht : 0 < t) (hl : t < p) (hu : 2*p ≤ u) (hD : ¬p ∣ D)
    (h : ∀ v, p ∣ v → W v = (D:ℤ)*pair p t v) : p ∣ (J u W).den := by
  by_contra hx
  have hy := local_sub hp (show Local p (J u W) from hx) (local_congr (u:=u) hp h)
  rw [sub_sub_cancel] at hy
  have hh : J u (pair p t) = (p:ℚ)*(((((2*p:ℕ):ℚ)^2)⁻¹-((p:ℚ)^2)⁻¹) -
      ((((2*t:ℕ):ℚ)^2)⁻¹-((t:ℚ)^2)⁻¹)) := by
    simpa only [J,div_eq_mul_inv] using pair_eval ht hl hu (fun v => ((v:ℚ)^2)⁻¹)
  have h1 : ¬p ∣ t := Nat.not_dvd_of_pos_of_lt ht hl
  have hlocal (b : ℕ) (hb : ¬p ∣ b) : Local p (((b:ℚ)^2)⁻¹) := by
    simpa using local_J hp hb 1
  have hz := local_prod hp (show Local p (D:ℚ) by simp [Local,hp.not_dvd_one])
    (local_prod hp (show Local p (p:ℚ) by simp [Local,hp.not_dvd_one])
      (local_sub hp (hlocal _ (hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide : 0<2)
        (by omega)) h1)) (hlocal _ h1)))
  have he := local_prod hp (local_int hp (-4)) (local_add hp hy hz)
  apply force_den hp (hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) h3) hD)
  convert he using 1
  rw [hh]
  push_cast
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

theorem large_level {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hlo : (32*n)/3 < p) (hhi : p ≤ (32*n)/2) :
    ∃ W, Admissible (32*n) (6*n) W ∧ Q (32*n) W = 0 ∧
      height (32*n) W ≤ cap (32*n) ∧ p ∣ (J (32*n) W).den := by
  let t := p-1
  let q := min p (6*n+1+order (6*n))
  have h2 : 2 < p := by omega
  have ht : 6*n < t := by unfold t;omega
  have hl : t < p := by unfold t;omega
  have hu : 2*p ≤ 32*n := by omega
  have hq : 6*n < q := by unfold q;omega
  have hqp : q ≤ p := min_le_left _ _
  have hr : order (6*n) < p := by unfold order;omega
  obtain ⟨hs,hlg,hm,h0,hi⟩ := pair_start hp h2 ht hl (by unfold t;omega) hu
  obtain ⟨f,hf⟩ := data_exists (32*n) (6*n) (pair p t)
  have hd := hf.coprime hp h2 hr hq hqp (min_le_right _ _) h0 hi
  obtain ⟨W,ha,hQ,hH,hv,_⟩ := correct hf hs hlg (pair_height (by omega) hl hu)
    hq (by omega) (by unfold order;omega)
  refine ⟨W,ha,by rw [hQ,hm,mul_zero],hH,pair_den hp (by omega) (by omega) hl hu hd
    (hv p hp h2 ?_)⟩
  rintro x hx hx' ⟨k,rfl⟩
  have hk : k = 1 := by
    have h : p * k < p * 2 := by omega
    have := lt_of_mul_lt_mul_left h (Nat.zero_le p)
    have : k ≠ 0 := by intro e;rw [e,mul_zero] at hx;omega
    omega
  subst k
  rw [mul_one] at hx' ⊢
  exact (min_eq_left hx').symm


end
end Moments.Grid
