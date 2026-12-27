module
public import Moments.Moves
@[expose] public section
open Finset
namespace Moments.Cycles
noncomputable section
variable {p m u : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma safe_valid {t : ℕ} (hm : m < p) (hu : 3*p ≤ u) (ht : t ∈ safe m p) :
    Valid u m p t := by
  have := mem_Icc.mp ht
  exact ⟨by omega,by omega,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩

lemma smooth_moves {a : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : m < p) (hu : 3*p ≤ u)
    (ha : a ∈ safe m p) {c : ℕ → ZMod p} (hc : (∑ j ∈ safe m p, c j) = 0) :
    ∃ w, Change u m p ((safe m p).card*(4*(p:ℤ))) w ∧
      ∀ i ≤ m, Red (S u i w) (-(frac (safe m p) c i - frac (safe m p) c (half p i)/2)) := by
  let z := fun j => ((c j).val:ℤ)
  have hz (j : ℕ) (_ : j ∈ safe m p) : |z j| ≤ p := by
    rw [show z j = ((c j).val:ℤ) from rfl,Nat.abs_cast]
    exact_mod_cast (c j).val_lt.le
  obtain ⟨w,hw,he⟩ := move_sum (T:=id) hp h2 (safe_valid hm hu ha)
    (fun _ h _ => safe_valid hm hu h) hz (by positivity)
  refine ⟨w,hw,fun i hi => ?_⟩
  rw [he]
  have h : (∑ j ∈ safe m p, c j*(smooth p a i - smooth p j i)) =
      -(frac (safe m p) c i - frac (safe m p) c (half p i)/2) := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hc,zero_mul,zero_sub]
    congr 1
    unfold frac
    rw [sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold smooth
    ring
  rw [← h]
  apply Red.sum
  intro j hj
  have he' : Red (z j:ℚ) (c j) := by simpa [z] using Red.int (p:=p) (z j)
  exact he'.mul ((smooth_red hp h2 hm hi ha).sub (smooth_red hp h2 hm hi hj))

lemma pole_moves {a n : ℕ} (hp : p.Prime) (h3 : 3 < p) (hm : 6*n < p)
    (hu : 3*p ≤ 32*n) (ha : a ∈ safe (6*n) p) {d : ℕ → ZMod p}
    (hd : ∀ j ∈ tailNodes (6*n) p, 16*n < pole (6*n) p j → d j = 0) :
    ∃ w, Change (32*n) (6*n) p ((tailNodes (6*n) p).card*(4*(p:ℤ)^2)) w ∧
      ∀ i ≤ 6*n, Red (S (32*n) i w)
        (if i = 0 then 0 else -(d i - rate (6*n) p i * d (half p i))) := by
  let s := tailNodes (6*n) p
  let T := pole (6*n) p
  let z := fun j => (p:ℤ)*(d j).val
  have hz (j : ℕ) (_ : j ∈ s) : |z j| ≤ (p:ℤ)^2 := by
    unfold z
    rw [abs_mul,Nat.abs_cast,Nat.abs_cast,sq]
    exact_mod_cast Nat.mul_le_mul_left p (d j).val_lt.le
  have ht (j : ℕ) (hj : j ∈ s) (he : z j ≠ 0) : Valid (32*n) (6*n) p (T j) := by
    have h := mem_Icc.mp hj
    have hl : T j ≤ 16*n := by
      by_contra! hl
      exact he (by simp [z,hd j hj hl])
    have e : ¬p ∣ j := Nat.not_dvd_of_pos_of_lt h.1 (by omega)
    refine ⟨by unfold T pole;split <;> omega,by omega,?_⟩
    unfold T pole
    split
    · exact fun h => e ((Nat.dvd_add_right (dvd_refl p)).mp h)
    exact e
  obtain ⟨w,hw,he⟩ := move_sum hp (by omega) (safe_valid hm hu ha) ht hz (by positivity)
  refine ⟨w,hw,fun i hi => ?_⟩
  rw [he]
  let A := fun j : ℕ => ((if i=j then (1:ZMod p) else 0) -
    if half p i = j then rate (6*n) p i else 0)
  have hsum : (∑ j ∈ s, d j*(0-A j)) =
      if i = 0 then 0 else -(d i - rate (6*n) p i * d (half p i)) := by
    by_cases h : i = 0
    · subst i
      have h0 : 0 ∉ s := by simp [s,tailNodes]
      simp [A,half,mul_sub,mul_ite,h0,sum_sub_distrib]
    have hh := half_spec hp (by omega) (by omega : 0 < i) (hi.trans_lt hm)
    have hi' : i ∈ s := mem_Icc.mpr ⟨by omega,by omega⟩
    have hi'' : half p i ∈ s := mem_Icc.mpr ⟨hh.1,by unfold half;split <;> omega⟩
    simp [h,A,mul_ite,mul_sub,sum_sub_distrib,hi',hi'',mul_comm]
  rw [← hsum]
  apply Red.sum
  intro j hj
  have hv : Red (((d j).val:ℤ):ℚ) (d j) := by simpa using Red.int (p:=p) ((d j).val:ℤ)
  have hr : Red ((p:ℚ)*effect a i) (0:ZMod p) := by
    simpa only [zero_mul] using p_red.mul (smooth_red hp (by omega) hm hi ha)
  convert hv.mul (hr.sub (pole_red hp h3 hi hm hj)) using 1
  unfold z
  push_cast
  ring

end
end Moments.Cycles
