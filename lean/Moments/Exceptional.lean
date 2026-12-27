module
public import Moments.Frontier
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section

def short (a : ℕ) : Vec := fun i =>
  if a = 1 then ([0,0,1,-9,18,-10] : List ℤ)[i]?.getD 0
  else ([0,0,0,1,-16,60,-80,35] : List ℤ)[i]?.getD 0

def len (a : ℕ) := 2*a+3
def profile (a q : ℕ) := L (len a) q (short a)

def Test (a : ℕ) : Prop :=
  (∀ i : Fin (a+1), short a i = 0) ∧ Q (len a) (short a) = 0 ∧
  (∀ i : Fin (a+1), S (len a) i (short a) = 0) ∧
  height (len a) (short a) ≤ 200 ∧ (J (len a) (short a)).num.natAbs = 1 ∧
  (J (len a) (short a)).den ≤ 315

set_option maxRecDepth 8000 in
theorem test_short {a : ℕ} (ha : a = 1 ∨ a = 2) : Test a := by
  rcases ha with rfl|rfl <;> unfold Test <;> decide +kernel

structure Base (u m p : ℕ) (w : Vec) : Prop where
  support : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0
  mass : Q u w = 0
  logs : ∀ q : ℕ, q.Prime → L u q w = profile (m/p) q
  bound : height u w ≤ 200
  jet : Local p ((p:ℚ)^2 * J u w) ∧ ¬p ∣ ((p:ℚ)^2 * J u w).num.natAbs
  zeros : ∀ i ≤ m, p ∣ i → S u i w = 0
  rest : ∀ i ≤ m, Local p (S u i w / (p:ℚ))

theorem base {u m p : ℕ} (hp : p.Prime) (hl : 315 < p) (hr : six (m/p) (u/p)) :
    ∃ w, Base u m p w := by
  have h : m/p=1 ∨ m/p=2 := by unfold six at hr;omega
  have hu : len (m/p)*p ≤ u := by
    rw [← Nat.le_div_iff_mul_le hp.pos]
    unfold len
    unfold six at hr
    omega
  obtain ⟨hs,hq,hv,hh,hn,hd⟩ := test_short h
  obtain ⟨w1,w2,w3,w4,w5,w6,w7⟩ := rescale_data (m:=m) (z:=short (m/p)) hp hu
    (fun i _ hi => hs ⟨i,by omega⟩) (fun i hi => hv ⟨i,by omega⟩) hq
  refine ⟨_,w1,w2,w3,w4.trans hh,?_,w6,w7⟩
  rw [w5,hn]
  exact ⟨Nat.not_dvd_of_pos_of_lt (Rat.den_pos _) (hd.trans_lt hl),hp.not_dvd_one⟩

/-- Rows only on the unit part. The last divided difference is twice R₂. -/
def row (u p i : ℕ) (y : Vec) : ℚ :=
  if i = 0 then S u 0 y
  else if i = p then (S u p y - S u 0 y)/p
  else if i = 2*p then (S u (2*p) y - 2*S u p y + S u 0 y)/(p:ℚ)^2
  else (p:ℚ)*S u i y

def rhs (u p i : ℕ) (w : Vec) : ℚ :=
  if p ∣ i then 0 else (p:ℚ)*S u i w

lemma Base.rhs_local {u p m : ℕ} {w : Vec} (hw : Base u m p w) (hp : p.Prime)
    {i : ℕ} (hi : i ≤ m) : Local p (rhs u p i w) := by
  unfold rhs
  split
  · simp [Local,hp.not_dvd_one]
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show (p:ℚ)*S u i w = (S u i w / (p:ℚ))*↑(p^2:ℕ) by push_cast;field_simp]
  exact local_prod hp (hw.rest i hi) (by simp [Local,hp.not_dvd_one])

def join (x y : Vec) (p : ℕ) : Vec := fun v => x v + p*y v

lemma S_join (u i : ℕ) (x y : Vec) (p : ℕ) :
    S u i (join x y p) = S u i x + p*S u i y := by
  simp only [S,join,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,mul_div_assoc,
    sum_add_distrib,Finset.mul_sum]

lemma row_join (u p i : ℕ) (x y : Vec) {r : ℕ} :
    row u p i (join x y r) = row u p i x + r*row u p i y := by
  unfold row
  split_ifs <;> simp only [S_join] <;> ring

structure UnitPart (u m p : ℕ) (b H : ℤ) (y : Vec) : Prop where
  support : ∀ v ∈ Icc 1 u, v ≤ m → y v = 0
  away : ∀ v, p ∣ v → y v = 0
  mass : Q u y = 0
  logs : ∀ q : ℕ, q.Prime → L u q y = b*profile (m/p) q
  bound : height u y ≤ H

lemma UnitPart.join_zero {r : ℕ} {u m p : ℕ} {x y : Vec} {b H K : ℤ}
    (hx : UnitPart u m p b H x) (hy : UnitPart u m p 0 K y) :
    UnitPart u m p b (H+r*K) (join x y r) := by
  constructor
  · intro v hv hi
    simp [join,hx.support _ hv hi,hy.support _ hv hi]
  · intro v hv
    simp [join,hx.away _ hv,hy.away _ hv]
  · have h : Q u (join x y r) = Q u x + r*Q u y := by
      simp [Q,join,sum_add_distrib,Finset.mul_sum]
    rw [h,hx.mass,hy.mass,mul_zero,add_zero]
  · intro q hq
    have h : L u q (join x y r) = L u q x + r*L u q y := by
      simp [L,join,sum_add_distrib,Finset.mul_sum,add_mul,mul_assoc]
    rw [h,hx.logs _ hq,hy.logs _ hq,Int.cast_zero,zero_mul,mul_zero,add_zero]
  · unfold height join
    apply (sum_le_sum fun _ _ => abs_add_le _ _).trans
    simp only [sum_add_distrib,abs_mul,Nat.abs_cast,← Finset.mul_sum]
    exact add_le_add hx.bound (mul_le_mul_of_nonneg_left hy.bound (by positivity))

/-- A single solve over the residue field. The two choices of b allow
    the same matrix to restore the initial log profile and to lift it. -/
def Span (u m p : ℕ) [Fact p.Prime] : Prop :=
  ∀ b : ℤ, b = -1 ∨ b = 0 → ∀ g : ℕ → ZMod p,
    ∃ y, UnitPart u m p b ((p:ℤ)^4) y ∧ ∀ i ≤ m, Red (row u p i y) (g i)

def liftCost (p : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => (p:ℤ)^4 + p * liftCost p k

variable {u m p : ℕ} [Fact p.Prime]

lemma lift_rows (hs : Span u m p) (k : ℕ) (hk : 0 < k)
    (b : ℤ) (hb : b = -1 ∨ b = 0) (f : ℕ → ℚ) (hf : ∀ i ≤ m, Local p (f i)) :
    ∃ y, UnitPart u m p b (liftCost p k) y ∧
      ∀ i ≤ m, Local p ((f i - row u p i y)/(p:ℚ)^k) := by
  induction k generalizing b f with
  | zero => omega
  | succ k ih =>
    let g := fun i => ((f i).num:ZMod p) / ((f i).den:ZMod p)
    obtain ⟨x,hx,hg⟩ := hs b hb g
    let t := fun i => (f i - row u p i x)/(p:ℚ)
    have ht (i : ℕ) (hi : i ≤ m) : Local p (t i) := by
      have he := (Cycles.reduce (hf i hi)).sub (hg i hi)
      change Red _ (g i - g i) at he
      rw [sub_self] at he
      exact he.divisible
    by_cases h : k = 0
    · subst k
      rw [liftCost,liftCost,mul_zero,add_zero,pow_one]
      exact ⟨x,hx,ht⟩
    obtain ⟨y,hy,hr⟩ := ih (by omega) 0 (Or.inr rfl) t ht
    refine ⟨_,hx.join_zero (r:=p) hy,fun i hi => ?_⟩
    rw [row_join]
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert hr i hi using 1
    unfold t
    rw [pow_succ]
    field_simp
    ring


omit [Fact p.Prime] in
lemma neg_local (hp : p.Prime) {x : ℚ} (h : Local p x) : Local p (-x) := by
  simpa using local_sub hp (show Local p 0 by simp [Local,hp.not_dvd_one]) h

omit [Fact p.Prime] in
lemma recover {w y : Vec} (hp : p.Prime) (hm : m/p ≤ 2) (hw : Base u m p w)
    (h : ∀ i ≤ m, Local p ((rhs u p i w + row u p i y)/(p:ℚ)^3))
    (i : ℕ) (hi : i ≤ m) :
    Local p (S u i (fun v => w v + y v)/(p:ℚ)^2) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : S u i (fun v => w v + y v) = S u i w + S u i y := by
    simp [S,add_div,sum_add_distrib]
  rw [he]
  have hi' := h i hi
  by_cases hd : p ∣ i
  · rw [hw.zeros i hi hd,zero_add]
    have hh (j : ℕ) (hj : j ≤ m) (hv : p ∣ j) : Local p (row u p j y/(p:ℚ)^3) := by
      simpa only [rhs,ite_eq_left hv,zero_add] using h j hj
    have h0 : Local p (S u 0 y/(p:ℚ)^3) := by
      simpa [row] using hh 0 (by omega) (dvd_zero _)
    have h1 (hl : p ≤ m) : Local p (S u p y/(p:ℚ)^3) := by
      have hr := hh p hl (dvd_refl _)
      rw [row,ite_eq_right hp.ne_zero,ite_eq_left rfl] at hr
      convert Grid.local_add hp h0 (local_prod hp hr
        (show Local p (p:ℚ) by simp [Local,hp.not_dvd_one])) using 1
      field_simp
      ring
    have h2 (hl : 2*p ≤ m) : Local p (S u (2*p) y/(p:ℚ)^3) := by
      have hr := hh (2*p) hl (dvd_mul_left _ _)
      rw [row,ite_eq_right (by have := hp.pos;omega : 2*p ≠ 0),
        ite_eq_right (by have := hp.pos;omega : 2*p ≠ p),ite_eq_left rfl] at hr
      have h2' := h1 (by omega)
      have hv := Grid.local_add hp (local_sub hp (Grid.local_add hp h2' h2') h0)
        (local_prod hp hr (show Local p (↑(p^2:ℕ):ℚ) by simp [Local,hp.not_dvd_one]))
      convert hv using 1
      push_cast
      field_simp
      ring
    have hs : Local p (S u i y/(p:ℚ)^3) := by
      obtain ⟨b,rfl⟩ := hd
      have hb := ((Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm] : b*p ≤ m)).trans hm
      interval_cases b
      · simpa using h0
      · simpa using h1 (by simpa using hi)
      · rw [mul_comm];exact h2 (by rwa [mul_comm])
    convert local_prod hp hs (show Local p (p:ℚ) by simp [Local,hp.not_dvd_one]) using 1
    field_simp
  · have h0 : i ≠ 0 := by rintro rfl;exact hd (dvd_zero _)
    have h1 : i ≠ p := by rintro rfl;exact hd (dvd_refl _)
    have h2 : i ≠ 2*p := by rintro rfl;exact hd (dvd_mul_left _ _)
    rw [rhs,ite_eq_right hd,row,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2] at hi'
    convert hi' using 1
    field_simp

omit [Fact p.Prime] in
lemma cost {p u : ℕ} (hp : 315 < p) (hu : p ≤ u) : 200 + liftCost p 3 ≤ 2^(5*u) := by
  have h : (p:ℤ) ≤ 2^(u/2) := by
    have hle : u ≤ 2^(u/2) := by
      have he' : (u/2-1)+2 ≤ 2^(u/2-1) := by
        have ht := Nat.lt_two_pow_self (n:=u/2-2)
        rw [show u/2-1 = (u/2-2)+1 by omega,pow_succ]
        omega
      calc
        _ ≤ ((u/2-1)+2)*2 := by omega
        _ ≤ 2^(u/2-1)*2 := Nat.mul_le_mul_right _ he'
        _ = _ := by rw [← pow_succ,show u/2-1+1 = u/2 by omega]
    exact_mod_cast hu.trans hle
  have h1 : (200:ℤ) ≤ p := by omega
  have h2 : (1:ℤ) ≤ p := by omega
  simp only [liftCost,mul_zero,add_zero]
  calc
    _ = 200+(p:ℤ)^4+(p:ℤ)^5+(p:ℤ)^6 := by ring
    _ ≤ (p:ℤ)^6+(p:ℤ)^6+(p:ℤ)^6+(p:ℤ)^6 := by
      gcongr
      · exact h1.trans (le_self_pow₀ h2 (by decide))
      all_goals omega
    _ = 2^2*(p:ℤ)^6 := by ring
    _ ≤ 2^2*((2:ℤ)^(u/2))^6 := by gcongr
    _ ≤ _ := by rw [← pow_mul,← pow_add];exact pow_le_pow_right₀ (by decide) (by omega)


theorem realize (hp : p.Prime) (hl : 315 < p) (hr : six (m/p) (u/p))
    (hs : Span u m p) :
    ∃ w, (∀ v ∈ Icc 1 u, v ≤ m → w v = 0) ∧ Q u w = 0 ∧
      (∀ q : ℕ, q.Prime → L u q w = 0) ∧ height u w ≤ 2^(5*u) ∧
      ¬p ∣ ((p:ℚ)^2 * J u w).num.natAbs ∧ ∀ i ≤ m, Local p (S u i w / (p:ℚ)^2) := by
  obtain ⟨x,hx⟩ := base hp hl hr
  obtain ⟨y,hy,he⟩ := lift_rows hs 3 (by decide) (-1) (Or.inl rfl) (fun i => -rhs u p i x)
    (fun _ hi => neg_local hp (hx.rhs_local hp hi))
  have hu : p ≤ u := by
    have he : 1 ≤ u/p := by unfold six at hr;omega
    simpa using (Nat.le_div_iff_mul_le hp.pos).mp he
  refine ⟨fun v => x v + y v,?_,?_,?_,?_,?_,?_⟩
  · intro v hv h
    dsimp only
    rw [hx.support _ hv h,hy.support _ hv h,add_zero]
  · unfold Q
    rw [sum_add_distrib]
    change Q u x + Q u y = 0
    rw [hx.mass,hy.mass,add_zero]
  · intro q hq
    have h : L u q (fun v => x v + y v) = L u q x + L u q y := by
      simp [L,add_mul,sum_add_distrib]
    rw [h,hx.logs _ hq,hy.logs _ hq]
    simp
  · unfold height
    apply (sum_le_sum fun _ _ => abs_add_le _ _).trans
    rw [sum_add_distrib]
    exact (add_le_add hx.bound hy.bound).trans (cost hl hu)
  · exact Cycles.jet_preserved hp hx.jet (fun v h => by rw [hy.away v h,add_zero])
  · apply recover hp (by unfold six at hr;omega) hx
    intro i hi
    have h := neg_local hp (he i hi)
    rwa [← neg_div,neg_sub,sub_neg_eq_add,add_comm] at h

end
end Moments.Exceptional

namespace Moments
open Filter Real Topology Exceptional

/-- The remaining statement only concerns solving a system modulo p. -/
def rankInput (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 315 < p → p ≤ 6*n → 32*n < p^2 →
    six (6*n/p) (32*n/p) → Span (32*n) (6*n) p

theorem six_of_rank {n : ℕ} (hn : 315^2 ≤ n) (h : rankInput n) : sixInput n := by
  intro p hp hm hs hr
  let : Fact p.Prime := ⟨hp⟩
  have hl : 315 < p := by nlinarith
  exact realize hp hl hr (h p hl hm hs hr)

theorem sharp_from_rank (hr : ∀ᶠ n : ℕ in atTop, rankInput n) :
    ∃ w : ℕ → Vec, (∀ᶠ n : ℕ in atTop, Admissible (32*n) (6*n) (w n) ∧
      0 < Q (32*n) (w n) ∧ 0 < J (32*n) (w n) ∧
      (height (32*n) (w n):ℝ) ≤ exp (406 * ((32*n:ℕ):ℝ))) ∧
      Tendsto (fun n => log |(J (32*n) (w n):ℝ)| / ((32*n:ℕ):ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  apply sharp_from_six
  filter_upwards [eventually_ge_atTop (315^2),hr] with n hn h using six_of_rank hn h

end Moments
