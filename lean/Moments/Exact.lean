module
public import Moments.Baseline

@[expose] public section
open Finset Real
namespace Moments
noncomputable section

/-- Prime exponents of the unrestricted value group. -/
def exponent (u p : ℕ) : ℕ :=
  let a := p.log u
  if a = 1 then (if 3*p ≤ u then 2 else if 2*p ≤ u then 1 else 0)
  else if 2*p^a ≤ u then 2*a else 2*a-1

def exactD (u : ℕ) := ∏ p ∈ u.primesLE, p ^ exponent u p

lemma ord_sub {p k : ℕ} {x y : ℚ} (hx : x.den.factorization p ≤ k)
    (hy : y.den.factorization p ≤ k) : (x-y).den.factorization p ≤ k := by
  have h := ord_mono (x-y).den_ne_zero (Nat.lcm_ne_zero x.den_ne_zero y.den_ne_zero)
    (Rat.sub_den_dvd_lcm x y) p
  rw [Nat.factorization_lcm x.den_ne_zero y.den_ne_zero, Finsupp.sup_apply] at h
  exact h.trans (sup_le hx hy)

lemma ord_sum {p k : ℕ} {s : Finset ℕ} {f : ℕ → ℚ}
    (hs : ∀ v ∈ s, (f v).den.factorization p ≤ k) :
    (∑ v ∈ s, f v).den.factorization p ≤ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, ← sub_neg_eq_add]
    exact ord_sub (hs i (by simp)) (by simpa using ih (fun v hv => hs v (by simp [hv])))

lemma unique_power {u p a m : ℕ} {w : Vec} (hp : p.Prime) (ha : 0 < a)
    (hu : u < 2*p^a) (hw : Admissible u m w) :
    (J u w).den.factorization p ≤ 2*a-1 := by
  have eq : J u w = J u w - S u 0 w / ((p^a:ℕ):ℚ) := by rw [hw.moments 0 (by omega)]; simp
  rw [eq,J,S,sum_div,← sum_sub_distrib]
  apply ord_sum
  intro v hv
  obtain ⟨hv,hvu⟩ := mem_Icc.mp hv
  simp only [Nat.cast_zero,sub_zero]
  by_cases h : p^a ∣ v
  · obtain ⟨t, rfl⟩ := h
    have ht : t = 1 := by
      have hh : t ≠ 0 := by intro e; simp [e] at hv
      have ht : t < 2 := by nlinarith [pow_pos hp.pos a]
      omega
    simp [ht,div_div, pow_two]
  · have hv0 : v ≠ 0 := by omega
    have hlt : v.factorization p < a :=
      lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hv0).mpr h)
    rw [div_div, ← Nat.cast_mul, ← Nat.cast_pow]
    apply ord_sub
    · refine (ord_mono (Rat.den_ne_zero _) (pow_ne_zero 2 hv0) (den_div _ _) p).trans ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]; omega
    · have hn := pow_ne_zero a hp.ne_zero
      refine (ord_mono (Rat.den_ne_zero _) (mul_ne_zero hv0 hn) (den_div _ _) p).trans ?_
      rw [Nat.factorization_mul hv0 hn, add_apply,Nat.factorization_pow,
        smul_apply,smul_eq_mul,hp.factorization_self]; omega

lemma local_exact {u p m : ℕ} {w : Vec} (hu : 9 ≤ u) (hp : p.Prime) (hpu : p ≤ u)
    (h : Admissible u m w) : (J u w).den.factorization p ≤ exponent u p := by
  have hL := Nat.lcmUpto_ne_zero u
  have hD := (J u w).den_ne_zero
  have hc := ord_mono hD (pow_ne_zero 2 hL) (coarse u w) p
  rw [Nat.factorization_pow,smul_apply,smul_eq_mul,Nat.factorization_lcmUpto u hp] at hc
  have ha := Nat.log_pos hp.one_lt hpu
  unfold exponent
  dsimp
  split
  · split
    · omega
    · split
      · have hm := medium h hp (by omega) (by omega)
        have eq : J u w = (p * J u w) / (p:ℚ) := by
          have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          field_simp
        have hd : (J u w).den ∣ (p * J u w).den * p := by
          conv_lhs => rw [eq]
          rw [div_eq_mul_inv]
          simpa [Rat.den_inv,hp.ne_zero] using Rat.mul_den_dvd (p * J u w) ((p:ℚ)⁻¹)
        have b := ord_mono hD (mul_ne_zero (Rat.den_ne_zero _) hp.ne_zero) hd p
        rw [Nat.factorization_mul (Rat.den_ne_zero _) hp.ne_zero, add_apply,
          Nat.factorization_eq_zero_of_not_dvd hm, hp.factorization_self] at b
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd (big h hp (by omega))]
  · split
    · exact hc
    · exact unique_power hp ha (by omega) h

theorem exact_denominator {u m : ℕ} {w : Vec} (hu : 9 ≤ u) (h : Admissible u m w) :
    (J u w).den ∣ exactD u := by
  unfold exactD
  have hp (p) (hi : p ∈ u.primesLE) := (Nat.mem_primesLE.mp hi).2
  have hz (p) (hi : p ∈ u.primesLE) : p ^ exponent u p ≠ 0 := pow_ne_zero _ (hp p hi).ne_zero
  apply (Nat.factorization_prime_le_iff_dvd (J u w).den_ne_zero (Finset.prod_ne_zero_iff.mpr hz)).mp
  intro p pp
  by_cases hpu : p ≤ u
  · rw [Nat.factorization_prod_apply hz]
    have le := Finset.single_le_sum (f := fun q : ℕ => (q ^ exponent u q).factorization p)
      (fun i _ => Nat.zero_le _) (Nat.mem_primesLE.mpr ⟨hpu,pp⟩)
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, pp.factorization_self,mul_one] at le
    exact (local_exact hu pp hpu h).trans le
  · have hd := ord_mono (J u w).den_ne_zero (pow_ne_zero 2 (Nat.lcmUpto_ne_zero u)) (coarse u w) p
    rw [Nat.factorization_pow,smul_apply,smul_eq_mul,Nat.factorization_lcmUpto u pp,
      Nat.log_of_lt (lt_of_not_ge hpu)] at hd
    omega

lemma Urow {u n : ℕ} (hn : 0 < n) (hu : 2*n ≤ u) :
    Rep u 0 (-log n - 2*log 2) (1/(2*(n:ℚ)^2)) := by
  have a := (atom hn (by omega : n ≤ u)).add
    ((atom (by omega : 1 ≤ 2*n) hu).scale (-2))
  have hq : (n:ℚ) ≠ 0 := by positivity
  have hr : (n:ℝ) ≠ 0 := by positivity
  push_cast at a
  rw [Real.log_mul (by norm_num) hr] at a
  convert a using 1 <;> field_simp <;> ring

lemma full_power {u p a : ℕ} (hu : 9 ≤ u) (hp : p.Prime) (ha : 2 ≤ a)
    (h : 2*p^a ≤ u) : Rep u 0 0 (1/((p^(2*a):ℕ):ℚ)) := by
  have ht : p^2 ≤ p^a := Nat.pow_le_pow_right hp.pos ha
  have hp3 : 3*p ≤ u := by nlinarith [hp.two_le]
  have hq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have v := (((((Urow (pow_pos hp.pos _) h).add
    ((Urow hp.pos (by omega : 2*p ≤ u)).scale (-a))).add
    ((Urow (by decide : 0 < 1) (by omega : 2*1 ≤ u)).scale (a-1))).scale 2).add
    ((square_row (by omega) hp.pos hp3).scale a)).add ((unit_value (by omega : 6 ≤ u)).scale (1-(a:ℤ)))
  push_cast at v ⊢
  rw [log_pow,log_one] at v
  rw [mul_comm 2 a, pow_mul]
  convert v using 1 <;> field_simp <;> ring


lemma log_correction {u p t : ℕ} (hu : 9 ≤ u) (hp : p.Prime)
    (hn : u < p^(t+2+1)) (h : p^(t+2) ≤ u) :
    Rep u 0 (((p:ℝ)*(t+2)-(t+1))*log p) 0 := by
  have ht : p^2 ≤ p^(t+2) := Nat.pow_le_pow_right hp.pos (by omega)
  have hp2 : 2*p ≤ u := by nlinarith [hp.two_le]
  have hq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have v := (Urow (by decide : 0 < 1) (by omega : 2*1 ≤ u)).add
    ((Urow hp.pos hp2).scale (-1))
  push_cast at v
  rw [log_one] at v
  suffices (Rep u 0 (log p) 0) ∨ (p = 2 ∧ t = 1) by
    rcases this with ok|⟨rfl,rfl⟩
    · have yy := ok.scale ((p:ℤ)*(t+2)-(t+1))
      push_cast at yy
      simpa using yy
    · have yy := (v.scale 4).add ((square_row (by omega : 6 ≤ u) (by decide : 0 < 2)
        (by omega)).scale (-6))
      convert yy using 1 <;> norm_num
  by_cases htwo : p = 2
  · subst p
    by_cases h12 : 12 ≤ u
    · left
      have ww := v.add ((square_row (by omega : 6 ≤ u) (by decide : 0 < 4)
        (by omega)).scale (-6))
      convert ww using 1 <;> norm_num
    · right
      have ht1 : t < 2 := by
        by_contra! bad
        have : 16 ≤ 2^(t+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ t+2)
        omega
      have ht2 : t ≠ 0 := by rintro rfl; norm_num at hn; omega
      exact ⟨rfl, by omega⟩
  · left
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two htwo
    have hp0 := hp.two_le
    have h3 : 3*p ≤ u := by nlinarith [show 3 ≤ p by omega]
    have ww := v.add ((square_row (by omega) hp.pos h3).scale (-2*(k:ℤ)*(k+1)))
    push_cast at ww
    have eq : (p:ℚ) = 2*k+1 := by exact_mod_cast hk
    convert ww using 1 <;> field_simp <;> try rw [eq]
    all_goals ring

lemma isolated_power {u p t : ℕ} (hu : 9 ≤ u) (hp : p.Prime)
    (hn : u < p^(t+2+1)) (h : p^(t+2) ≤ u) :
    Rep u 0 0 (1/((p^(2*(t+2)-1):ℕ):ℚ)) := by
  have he : p^(t+1) ≤ u := (Nat.pow_le_pow_right hp.pos (by omega : t+1 ≤ t+2)).trans h
  have v := ((((atom (pow_pos hp.pos _) h).scale p).add
      ((atom (pow_pos hp.pos _) he).scale (-1))).add
      ((log_correction hu hp hn h).scale (-1))).scale (-1)

  have hq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 := hp.two_le
  have hpow : Rep u 0 0 (1/((p:ℚ)^(t+1))^2) := by
    by_cases ht : t = 0
    · subst t
      have h3 : 3*p ≤ u := by
        norm_num at h
        by_cases h3 : 3 ≤ p
        · nlinarith
        · omega
      simpa using square_row (by omega : 6 ≤ u) hp.pos h3
    · have hh : 2*p^(t+1) ≤ u := by
        rw [pow_succ] at h
        nlinarith [Nat.zero_le (p^(t+1))]
      have ha := full_power hu hp (by omega : 2 ≤ t+1) hh
      rw [mul_comm 2 (t+1),pow_mul] at ha
      simpa using ha
  have yy := (v.scale (-1)).add hpow
  push_cast at yy ⊢
  rw [log_pow,log_pow] at yy
  push_cast at yy
  rw [show 2*(t+2)-1 = (t+1)*2+1 by omega, pow_succ, pow_mul]
  rw [show (p:ℚ)^(t+2) = (p:ℚ)^(t+1)*p from pow_succ _ _] at yy
  convert yy using 1 <;> field_simp <;> ring

lemma exact_prime {u p : ℕ} (hu : 9 ≤ u) (hp : p.Prime) (hpu : p ≤ u) :
    Rep u 0 0 (1/((p^(exponent u p):ℕ):ℚ)) := by
  have ha := Nat.log_pos hp.one_lt hpu
  have hl := Nat.pow_log_le_self p (by omega : u ≠ 0)
  have hb := Nat.lt_pow_succ_log_self hp.one_lt u
  unfold exponent
  dsimp
  split
  · split
    · simpa using square_row (by omega : 6 ≤ u) hp.pos (by omega)
    · split
      · have h3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
        rw [pow_one]
        exact Rep.bez hp.pos h3.isCoprime
          (by simpa using simple_row (by omega : 6 ≤ u) hp.pos (by omega)) (by omega)
      · simpa using unit_value (by omega : 6 ≤ u)
  · split
    · exact full_power hu hp (by omega) (by assumption)
    · have ht : p.log u = p.log u - 2 + 2 := by omega
      rw [ht] at hl hb ⊢
      exact isolated_power hu hp hb hl

theorem exact_unit {u : ℕ} (hu : 9 ≤ u) : Rep u 0 0 (1/(exactD u:ℚ)) := by
  apply products (by omega) (fun p hp => (Nat.mem_primesLE.mp hp).2)
  intro p hp
  exact exact_prime hu (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1

/-- Complete equality of the value group with the integer multiples of 1/D. -/
theorem value_group {u : ℕ} (hu : 9 ≤ u) (x : ℚ) :
    (∃ w, Admissible u 0 w ∧ J u w = x) ↔ ∃ z : ℤ, x = z/(exactD u:ℚ) := by
  constructor
  · rintro ⟨w,h,rfl⟩
    have hd := exact_denominator hu h
    have hn : (exactD u : ℚ) ≠ 0 := by
      have h0 : 0 < exactD u := prod_pos fun _ hi => pow_pos (Nat.mem_primesLE.mp hi).2.pos _
      positivity
    obtain ⟨k,hk⟩ := hd
    refine ⟨(J u w).num * k, (eq_div_iff hn).mpr ?_⟩
    rw [hk,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,Int.cast_mul,Int.cast_natCast]
  · rintro ⟨z,rfl⟩
    apply baseline_value
    simpa [div_eq_mul_inv] using (exact_unit hu).scale z

end
end Moments
