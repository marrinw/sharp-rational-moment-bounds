module
public import Moments.CycleWeights
public import Moments.Residues
public import Moments.Lift
@[expose] public section
open Finset
namespace Moments.Cycles
noncomputable section

def triple (t : ℕ) : Vec := fun v =>
  ((if v = t then 1 else 0) - (if v = 2*t then 4 else 0)) + (if v = 3*t then 3 else 0)

lemma triple_eval {u t : ℕ} (ht : 0 < t) (hu : 3*t ≤ u) (g : ℕ → ℚ) :
    (∑ v ∈ Icc 1 u, (triple t v:ℚ)*g v) = g t - 4*g (2*t) + 3*g (3*t) := by
  have h1 : t ∈ Icc 1 u := mem_Icc.mpr ⟨ht,by omega⟩
  have h2 : 2*t ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,by omega⟩
  have h3 : 3*t ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,hu⟩
  simp [triple,add_mul,sub_mul,ite_mul,sum_add_distrib,sum_sub_distrib,h1,h2,h3]

lemma triple_values {u t : ℕ} (ht : 0 < t) (hu : 3*t ≤ u) :
    Q u (triple t) = 0 ∧ S u 0 (triple t) = 0 ∧
    J u (triple t) = 1/(3*(t:ℚ)^2) ∧ height u (triple t) ≤ 8 ∧
    ∀ r, L u r (triple t) = -4*((2:ℕ).factorization r:ℚ) + 3*((3:ℕ).factorization r:ℚ) := by
  have he := triple_eval ht hu
  have ht0 : (t:ℚ) ≠ 0 := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Int.cast_injective (α:=ℚ)
    have h := he (fun _ => 1)
    norm_num [Q] at h ⊢
    exact h
  · unfold S
    simp only [div_eq_mul_inv]
    rw [he]
    push_cast
    field_simp
    ring
  · unfold J
    simp only [div_eq_mul_inv]
    rw [he]
    push_cast
    field_simp
    ring
  · have h1 : t ∈ Icc 1 u := mem_Icc.mpr ⟨ht,by omega⟩
    have h2 : 2*t ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,by omega⟩
    have h3 : 3*t ∈ Icc 1 u := mem_Icc.mpr ⟨by omega,hu⟩
    unfold height triple
    apply (sum_le_sum fun _ _ => (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    norm_num [apply_ite abs,sum_add_distrib,h1,h2,h3]
  · intro r
    rw [L,he,Nat.factorization_mul (by decide) ht.ne',Nat.factorization_mul (by decide) ht.ne',
      add_apply,add_apply]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime]

def momentMod (p i d : ℕ) [Fact p.Prime] : ZMod p :=
  -(1 / (↑i + ↑(1:ℕ)*↑d)) + 4 / (↑i + ↑(2:ℕ)*↑d) - 3 / (↑i + ↑(3:ℕ)*↑d)

lemma triple_mod {u i d : ℕ} (hi : 0 < i) (hd : i+3*d < p) (hu : 3*p ≤ u) :
    Red (S u i (triple (p-d))) (momentMod p i d) := by
  have h (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      Red (((↑(j*(p-d):ℕ):ℚ)-i)⁻¹) (-(1/((i:ZMod p)+(j:ZMod p)*(d:ZMod p)))) := by
    have hn : (↑(i+j*d:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := Nat.mul_le_mul_right d hj';omega)
    have e : (↑(j*(p-d):ℕ):ZMod p)-(i:ZMod p) = -((i:ZMod p)+(j:ZMod p)*(d:ZMod p)) := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega),ZMod.natCast_self]
      ring
    have hr : Red ((↑(j*(p-d):ℕ):ℚ)-i) ((↑(j*(p-d):ℕ):ZMod p)-(i:ZMod p)) := by
      simpa using (Red.int (p:=p) (↑(j*(p-d):ℕ))).sub (Red.int i)
    rw [e] at hr
    push_cast at hn
    simpa only [one_div,inv_neg] using Red.one.div hr (neg_ne_zero.mpr hn)
  have h1 := h 1 (by decide) (by decide)
  rw [one_mul] at h1
  have h4 : Red 4 (4:ZMod p) := by simpa using (Red.int (p:=p) 4)
  have h3 : Red 3 (3:ZMod p) := by simpa using (Red.int (p:=p) 3)
  unfold S
  simp only [div_eq_mul_inv]
  rw [triple_eval (by omega) (by omega)]
  convert (h1.sub (h4.mul (h 2 (by decide) (by decide)))).add
    (h3.mul (h 3 (by decide) (by decide))) using 1
  unfold momentMod
  ring

lemma triple_jet {u d : ℕ} (hd : 0 < d) (hp : 3 < p) (hl : d < p) (hu : 3*p ≤ u) :
    Red ((p:ℚ)^2 * J u (triple (p-d))) (0:ZMod p) := by
  have h3 : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (show (↑(3:ℕ):ZMod p) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have ht : (↑(p-d:ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have ha : Red (p:ℚ) (0:ZMod p) := by simpa using Red.int (p:=p) p
  have hb : Red (↑(p-d:ℕ):ℚ) (↑(p-d:ℕ):ZMod p) := by simpa using Red.int (p:=p) ↑(p-d:ℕ)
  have hc : Red 3 (3:ZMod p) := by simpa using Red.int (p:=p) 3
  rw [(triple_values (by omega : 0 < p-d) (by omega : 3*(p-d) ≤ u)).2.2.1,sq,sq]
  simpa using (ha.mul ha).mul (Red.one.div (hc.mul (hb.mul hb)) (mul_ne_zero h3 (mul_ne_zero ht ht)))

lemma mix_moments (u i : ℕ) (s : Finset ℕ) (z : ℕ → ℤ) (w : ℕ → Vec) :
    S u i (mix s z w) = ∑ d ∈ s, S u i (w d)*(z d:ℚ) := by
  simp only [S,div_eq_mul_inv]
  exact weighted_mix ..

lemma mix_logs (u i : ℕ) (s : Finset ℕ) (z : ℕ → ℤ) (w : ℕ → Vec) :
    L u i (mix s z w) = ∑ d ∈ s, L u i (w d)*(z d:ℚ) := weighted_mix ..

structure Start (u m p : ℕ) (w : Vec) : Prop where
  support : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0
  mass : Q u w = 0
  logs : ∀ r : ℕ, r.Prime → L u r w = 0
  height_le : height u w ≤ 2^(4*u)
  jet : Local p ((p:ℚ)^2 * J u w) ∧ ¬ p ∣ ((p:ℚ)^2 * J u w).num.natAbs
  base : S u 0 w = 0
  moments : ∀ i ≤ m, Local p (S u i w)
  cycles : ∀ i ∈ trapped m p, Local p (S u i w / (p:ℚ))

omit [Fact p.Prime] in
lemma middle_height {m u : ℕ} {z : ℕ → ℤ} (hp : 3 < p) (hu : 3*p ≤ u) (hr : Room m p)
    (hz : ∀ d ∈ shifts m p, |z d| ≤ 1+(p:ℤ)^2) :
    height u (fun v => triple p v - mix (shifts m p) z (fun d => triple (p-d)) v) ≤
      2^(4*u) := by
  unfold Room at hr
  have hh (d : ℕ) (hd : d ∈ shifts m p) : height u (triple (p-d)) ≤ 8 := by
    have := (mem_Icc.mp hd).2
    exact (triple_values (by omega : 0 < p-d) (by omega : 3*(p-d) ≤ u)).2.2.2.1
  have he : height u (triple p) ≤ 8 := (triple_values (by omega : 0 < p) hu).2.2.2.1
  unfold height
  apply (sum_le_sum fun _ _ => abs_sub _ _).trans
  rw [sum_add_distrib]
  apply (add_le_add he (mix_height hh hz (by positivity))).trans
  have hc : ((shifts m p).card:ℤ) ≤ (p:ℤ) := by
    exact_mod_cast (show (shifts m p).card ≤ p by unfold shifts;rw [Nat.card_Icc];omega)
  have h1 : (p:ℤ)+1 ≤ 2^u := by
    exact_mod_cast (show p+1 ≤ 2^u by have := Nat.lt_two_pow_self (n:=u);omega)
  calc
    _ ≤ 8+(p:ℤ)*(8*(1+(p:ℤ)^2)) := by gcongr
    _ ≤ 2^3*((p:ℤ)+1)^3 := by nlinarith [Int.natCast_nonneg p,sq_nonneg (p:ℤ)]
    _ ≤ 2^3*((2:ℤ)^u)^3 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by decide) (by omega)

lemma cycle_zero {m i : ℕ} {z : ℕ → ℤ} (hi : i ∈ trapped m p)
    (hz : ∀ i ∈ trapped m p, ∀ j ∈ Icc (1:ℕ) 3,
       (∑ d ∈ shifts m p, (z d:ZMod p)/(↑i+↑j*↑d)) = 0) :
    (∑ d ∈ shifts m p, momentMod p i d * (z d:ZMod p)) = 0 := by
  have he (j : ℕ) (hj : j ∈ Icc 1 3) (a : ZMod p) :
      (∑ d ∈ shifts m p, (a/((i:ZMod p)+↑j*↑d)) * (z d:ZMod p)) = 0 := by
    rw [← mul_zero a,← hz i hi j hj,Finset.mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  simp only [momentMod,sub_mul,add_mul,neg_mul,sum_sub_distrib,sum_add_distrib,sum_neg_distrib,
    he 1 (by decide) 1,he 2 (by decide) 4,he 3 (by decide) 3,neg_zero,add_zero,sub_zero]


theorem middle_start {m u : ℕ} (hp : 3 < p) (hu : 3*p ≤ u) (hr : Room m p) :
    ∃ w, Start u m p w := by
  classical
  obtain ⟨z,hz,hb,hc⟩ := cycle_weights hp hr
  let s := shifts m p
  let b := fun d => triple (p-d)
  let y := mix s z b
  let w := fun v => triple p v - y v
  have hroom := hr
  unfold Room at hroom
  have hd (d : ℕ) (h : d ∈ s) : 0 < d ∧ m+3*d < p := by
    have := mem_Icc.mp h
    omega
  have ht (d : ℕ) (h : d ∈ s) := triple_values
    (show 0 < p-d by have := hd d h;omega) (by omega : 3*(p-d) ≤ u)
  obtain ⟨hQ,hS,hJ,_,hL⟩ := triple_values (show 0 < p by omega) hu
  have he (i : ℕ) : S u i w = S u i (triple p) - ∑ d ∈ s, S u i (b d)*(z d:ℚ) := by
    rw [← mix_moments]
    simp only [S,w,y,Int.cast_sub,sub_div,sum_sub_distrib]
  have hm (i : ℕ) (hi : i ≤ m) (hi0 : 0 < i) :
      Red (S u i w) (0 - ∑ d ∈ s, momentMod p i d * (z d:ZMod p)) := by
    rw [he]
    apply Red.sub
    · have h := triple_mod (d:=0) hi0 (by omega : i+3*0 < p) hu
      rw [tsub_zero,show momentMod p i 0 = 0 by simp [momentMod];ring] at h
      exact h
    exact Red.sum fun d hd' =>
      (triple_mod hi0 (by have := hd d hd';omega : i+3*d < p) hu).mul (Red.int _)
  have hzero : S u 0 w = 0 := by
    rw [he,hS,sum_eq_zero (fun d h => mul_eq_zero_of_left (ht d h).2.1 _),sub_zero]
  refine ⟨w,?_,?_,?_,middle_height hp hu hr hb,?_,hzero,?_,?_⟩
  · intro v _ hv
    have hv' (t : ℕ) (hl : m < t) : triple t v = 0 := by
      simp [triple,show v ≠ t by omega,show v ≠ 2*t by omega,show v ≠ 3*t by omega]
    unfold w y mix
    rw [hv' p (by omega),sum_eq_zero,sub_zero]
    intro d h
    have := hd d h
    rw [show b d = triple (p-d) from rfl,hv' _ (by omega),zero_mul]
  · have h : Q u w = Q u (triple p) - Q u y := by simp [Q,w,sum_sub_distrib]
    rw [h,hQ,Q_mix,sum_eq_zero (fun d he' => mul_eq_zero_of_left (ht d he').1 _),sub_zero]
  · intro r _
    have h : L u r w = L u r (triple p) - L u r y := by
      simp [w,L,sub_mul,sum_sub_distrib]
    have hz' : (∑ d ∈ s, (z d:ℚ)) = 1 := by exact_mod_cast hz
    rw [h,hL,mix_logs]
    rw [sum_congr (s₂:=s) rfl (show ∀ d ∈ s, L u r (b d)*(z d:ℚ) =
      (-4*((2:ℕ).factorization r:ℚ) + 3*((3:ℕ).factorization r:ℚ))*(z d:ℚ)
      from fun d h => congrArg (· * (z d:ℚ)) ((ht d h).2.2.2.2 r))]
    rw [← Finset.mul_sum,hz',mul_one,sub_self]
  · have h3 : (3:ZMod p) ≠ 0 := by
      exact_mod_cast (show (↑(3:ℕ):ZMod p) ≠ 0 by
        rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) hp)
    have hr' : Red ((p:ℚ)^2 * J u (triple p)) (1/(3:ZMod p)) := by
      have hp0 : (p:ℚ) ≠ 0 := by positivity
      rw [hJ,show (p:ℚ)^2*(1/(3*(p:ℚ)^2)) = 1/3 by field_simp]
      exact Red.one.div (by simpa using Red.int (p:=p) 3) h3
    have hy : Red ((p:ℚ)^2*J u y) (0:ZMod p) := by
      rw [J_mix,Finset.mul_sum,← sum_const_zero (s:=s)]
      apply Red.sum
      intro d h
      have hh := hd d h
      rw [← mul_assoc]
      simpa only [zero_mul] using (triple_jet hh.1 hp (by omega) hu).mul (Red.int (z d))
    have h : J u w = J u (triple p) - J u y := by simp [w,J,sub_div,sum_sub_distrib]
    rw [h,mul_sub]
    exact ⟨(hr'.sub hy).integral,(hr'.sub hy).unit (by simp [h3])⟩
  · intro i hi
    by_cases hi0 : i = 0
    · subst i;rw [hzero];exact (Red.zero (p:=p)).integral
    exact (hm i hi (by omega)).integral
  · intro i hi
    have hh := mem_Icc.mp (mem_filter.mp hi).1
    have h := hm i hh.2 hh.1
    unfold s at h
    rw [cycle_zero hi hc,sub_zero] at h
    exact h.divisible


end
end Moments.Cycles
