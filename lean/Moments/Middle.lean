module
public import Moments.Pairing
public import Moments.Upper
@[expose] public section

open Finset
namespace Moments.Cycles
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma reduce {x : ℚ} (hx : Local p x) :
    Red x ((x.num:ZMod p) / (x.den:ZMod p)) := by
  have h : (x.den:ZMod p) ≠ 0 := fun e => hx ((ZMod.natCast_eq_zero_iff ..).mp e)
  exact ⟨x.num,x.den,by simpa using h,by simp,
    by rw [Int.cast_natCast,div_mul_cancel₀ _ h]⟩

lemma reduce_zero {x : ℚ} (hx : Local p (x/(p:ℚ))) : Red x (0:ZMod p) := by
  have h := (reduce hx).mul p_red
  rw [div_mul_cancel₀ _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℚ) ≠ 0),mul_zero] at h
  exact h

lemma Start.residues {u m : ℕ} {w : Vec} (h : Start u m p w) :
    ∃ g : ℕ → ZMod p, (∀ i ∈ trapped m p, g i = 0) ∧
      ∀ i ≤ m, Red (S u i w) (if i = 0 then 0 else g i) := by
  refine ⟨fun i => if i ∈ trapped m p then 0 else
    ((S u i w).num:ZMod p) / ↑(S u i w).den,fun i hi => ite_eq_left hi,fun i hi => ?_⟩
  by_cases he : i = 0
  · subst i;rw [h.base,ite_eq_left rfl];exact Red.zero
  rw [ite_eq_right he]
  dsimp only
  split
  · rename_i ht
    exact reduce_zero (h.cycles i ht)
  exact reduce (h.moments i hi)

omit [Fact p.Prime] in
lemma combine_height {u m : ℕ} (hp : 3 < p) (hu : 3*p ≤ u) (hm : m < p) :
    (2:ℤ)^(4*u) + ((safe m p).card*(4*(p:ℤ)) + (tailNodes m p).card*(4*(p:ℤ)^2)) ≤
      2^(5*u) := by
  have h1 : ((safe m p).card:ℤ) ≤ p := by
    exact_mod_cast (show (safe m p).card ≤ p by unfold safe;rw [Nat.card_Icc];omega)
  have h2 : ((tailNodes m p).card:ℤ) ≤ p := by
    exact_mod_cast (show (tailNodes m p).card ≤ p by unfold tailNodes;rw [Nat.card_Icc];omega)
  have h3 : (p:ℤ) ≤ 2^u := by
    exact_mod_cast (show p ≤ 2^u by have := Nat.lt_two_pow_self (n:=u);omega)
  have he : (p:ℤ) ≤ (p:ℤ)^2 := by
    have ht : (3:ℤ) < p := by exact_mod_cast hp
    nlinarith
  calc
    _ ≤ (2:ℤ)^(4*u)+((p:ℤ)*(4*(p:ℤ)^2)+(p:ℤ)*(4*(p:ℤ)^2)) := by gcongr
    _ = (2:ℤ)^(4*u)+2^3*(p:ℤ)^3 := by ring
    _ ≤ (2:ℤ)^(4*u)+2^3*((2:ℤ)^u)^3 := by gcongr
    _ ≤ (2:ℤ)^(4*u)+2^(4*u) := by
      rw [← pow_mul,← pow_add]
      exact add_le_add le_rfl (pow_le_pow_right₀ (by decide) (by omega))
    _ ≤ _ := by rw [← two_mul,← pow_succ'];exact pow_le_pow_right₀ (by decide) (by omega)

theorem adjust {n : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (h3 : 3 < p)
    (hm : 6*n < p) (hu : 3*p ≤ 32*n) (hr : Room (6*n) p)
    {w : Vec} (h : Start (32*n) (6*n) p w) :
    ∃ W, (∀ v ∈ Icc 1 (32*n), v ≤ 6*n → W v = 0) ∧ Q (32*n) W = 0 ∧
      (∀ r : ℕ, r.Prime → L (32*n) r W = 0) ∧ height (32*n) W ≤ 2^(5*(32*n)) ∧
      (∀ v, p ∣ v → W v = w v) ∧ ∀ i ≤ 6*n, Local p (S (32*n) i W / (p:ℚ)) := by
  have hgap : 6*n+3 < p := by unfold Room at hr;omega
  have ha : p-1 ∈ safe (6*n) p := mem_Icc.mpr ⟨by omega,le_rfl⟩
  obtain ⟨g,hg,hrg⟩ := h.residues
  obtain ⟨c,d,hc,hd,he⟩ := split_data hn hp hm hu g hg
  obtain ⟨x,hx,hs⟩ := smooth_moves hp (by omega) hm hu ha hc
  obtain ⟨y,hy,ht⟩ := pole_moves hp h3 hm hu ha hd
  let z := fun v => x v + y v
  have hz := hx.add hy
  let W := fun v => w v + z v
  refine ⟨W,?_,?_,?_,?_,?_,?_⟩
  · intro v hv hl
    unfold W z
    rw [h.support v hv hl,hz.support v hl,zero_add]
  · have e : Q (32*n) W = Q (32*n) w + Q (32*n) z := by simp [Q,W,sum_add_distrib]
    rw [e,h.mass,show Q (32*n) z = 0 from hz.mass,add_zero]
  · intro r hpr
    have e : L (32*n) r W = L (32*n) r w + L (32*n) r z := by
      simp [L,W,add_mul,sum_add_distrib]
    rw [e,h.logs r hpr,show L (32*n) r z = 0 from hz.logs r,add_zero]
  · unfold height W
    apply (sum_le_sum fun _ _ => abs_add_le _ _).trans
    rw [sum_add_distrib]
    exact (add_le_add h.height_le hz.bound).trans (combine_height h3 hu hm)
  · intro v hv
    unfold W z
    rw [hz.away v hv,add_zero]
  · intro i hi
    have e : S (32*n) i W = S (32*n) i w + (S (32*n) i x + S (32*n) i y) := by
      simp [W,z,S,add_div,sum_add_distrib]
    rw [e]
    apply Red.divisible
    convert (hrg i hi).add ((hs i hi).add (ht i hi)) using 1
    rw [← he i hi]
    split <;> ring

lemma jet_preserved {u : ℕ} {w W : Vec} (hp : p.Prime)
    (hj : Local p ((p:ℚ)^2 * J u w) ∧ ¬ p ∣ ((p:ℚ)^2 * J u w).num.natAbs)
    (hv : ∀ v, p ∣ v → W v = w v) : ¬ p ∣ ((p:ℚ)^2 * J u W).num.natAbs := by
  let x := (p:ℚ)^2 * J u w
  have ht : Local p (J u W - J u w) := by
    simpa using Grid.local_congr (u:=u) (D:=1) (W:=W) (w:=w) hp
      (fun v h => by simpa using hv v h)
  have hn : (x.num:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    exact hj.2 (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  have hd : (x.den:ZMod p) ≠ 0 := fun e => hj.1 ((ZMod.natCast_eq_zero_iff ..).mp e)
  have he := (reduce hj.1).add ((p_red.mul p_red).mul (reduce ht))
  rw [show (p:ℚ)^2*J u w+(p:ℚ)*p*(J u W-J u w) = (p:ℚ)^2*J u W by ring,
    zero_mul,zero_mul,add_zero] at he
  exact he.unit (div_ne_zero hn hd)

omit [Fact p.Prime] in
theorem middle_level {n : ℕ} (hn : 3 ≤ n) : middleInput n := by
  intro p hp hm hu hr
  let : Fact p.Prime := ⟨hp⟩
  have h3 : 3 < p := by omega
  have hu' : 3*p ≤ 32*n := by omega
  obtain ⟨w,hw⟩ := middle_start h3 hu' hr
  obtain ⟨W,hs,hq,hl,hh,hv,hi⟩ := adjust hn hp h3 hm hu' hr hw
  have hsq : 32*n < p^2 := by nlinarith
  exact Grid.lift hp (by omega) (by unfold Grid.order;omega) hsq hs hq hl hh
    (jet_preserved hp hw.jet hv) (Or.inl ⟨Or.inr hm,hi⟩)


end
end Moments.Cycles
