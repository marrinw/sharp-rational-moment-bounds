module
public import Moments.Exceptional
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section
variable {n u m p : ℕ}

def entry (p i v : ℕ) : ℚ :=
  if i = 0 then 1/(v:ℚ)
  else if i = p then 1/((v:ℚ)*((v:ℚ)-p))
  else if i = 2*p then 2/((v:ℚ)*((v:ℚ)-p)*((v:ℚ)-2*p))
  else (p:ℚ)/((v:ℚ)-i)

lemma row_sum {y : Vec} (hp : p.Prime) (ha : ∀ v, p ∣ v → y v = 0) (i : ℕ) :
    row u p i y = ∑ v ∈ Icc 1 u, y v * entry p i v := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold row S
  split_ifs <;> (try simp only [Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib,sum_div]) <;>
    apply sum_congr rfl <;> intro v _ <;> by_cases hv : p ∣ v
  all_goals try simp only [ha v hv,Int.cast_zero,zero_div,mul_zero,sub_zero,add_zero,zero_mul]
  all_goals
    have hv0 : (v:ℚ) ≠ 0 := by
      exact_mod_cast (show v ≠ 0 by rintro rfl;exact hv (dvd_zero _))
    have hv1 : (v:ℚ)-p ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show v ≠ p by rintro rfl;exact hv (dvd_refl _)))
    have hv2 : (v:ℚ)-2*p ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show v ≠ 2*p by rintro rfl;exact hv (dvd_mul_left _ _)))
    unfold entry
    split_ifs
    push_cast
    field_simp
  all_goals ring

lemma entry_local {v i : ℕ} (hp : p.Prime) (hu : u < p^2)
    (hv : v ≤ u) (hi : i < v) (h : ¬ p ∣ v) : Local p (entry p i v) := by
  have hh (d : ℕ) (hd : p ∣ d) : Local p (1/((v:ℚ)-d)) := by
    have hn : ¬ (p:ℤ) ∣ (v:ℤ)-d := fun e => h (Int.natCast_dvd_natCast.mp
      (by simpa using dvd_add e (Int.natCast_dvd_natCast.mpr hd)))
    simpa using Grid.local_rat 1 _ hn
  have h0 : Local p (1/(v:ℚ)) := by simpa using hh 0 (dvd_zero _)
  have h1 := hh p (dvd_refl _)
  unfold entry
  split_ifs
  · exact h0
  · simpa [div_eq_mul_inv,mul_comm] using local_prod hp h0 h1
  · have h2 := hh (2*p) (dvd_mul_left _ _)
    convert local_prod hp (Grid.local_int hp 2) (local_prod hp (local_prod hp h0 h1) h2) using 1
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [← Nat.cast_sub hi.le]
  by_cases e : p ∣ v-i
  · obtain ⟨a,ha⟩ := e
    have hn : ¬ p ∣ a := by
      intro he
      have hle : p^2 ≤ v-i :=
        Nat.le_of_dvd (by omega) (by rw [ha,sq];exact mul_dvd_mul dvd_rfl he)
      omega
    rw [ha,Nat.cast_mul,show (p:ℚ)/((p:ℚ)*a) = 1/a by
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [← mul_div_mul_left 1 (a:ℚ) hp0,mul_one]]
    simpa using local_quot 1 hn
  simpa using local_quot p e

lemma UnitPart.local_row {y : Vec} {b H : ℤ} (h : UnitPart u m p b H y) (hp : p.Prime)
    (hu : u < p^2) {i : ℕ} (hi : i ≤ m) : Local p (row u p i y) := by
  rw [row_sum hp h.away]
  apply local_sum hp
  intro v hv
  by_cases hs : v ≤ m
  · simp [h.support v hv hs,Local,hp.not_dvd_one]
  by_cases hd : p ∣ v
  · simp [h.away v hd,Local,hp.not_dvd_one]
  exact local_prod hp (Grid.local_int hp _) (entry_local hp hu (mem_Icc.mp hv).2 (by omega) hd)

/-- Move the short vector to multiples of 3n+1. All nonzero entries of
    the copy are units at p, and the logarithm profile is unchanged. -/
lemma log_copy (hn : 3 ≤ n) (hp : p.Prime) (hl : 315 < p)
    (hr : six (6*n/p) (32*n/p)) {b : ℤ} (hb : b = -1 ∨ b = 0) :
    ∃ y, UnitPart (32*n) (6*n) p b 200 y := by
  rcases hb with rfl|rfl
  swap
  · exact ⟨0,by constructor <;> simp [Q,L,height]⟩
  let a := 6*n/p
  let t := 3*n+1
  let B := len a
  let z := short a
  have ha : a = 1 ∨ a = 2 := by unfold a;unfold six at hr;omega
  have hB : B ≤ 7 := by unfold B len;omega
  have ht : ¬p ∣ t := by
    unfold t
    by_cases h : a = 1
    · have he : 32*n/p < 9 := by unfold a at h;unfold six at hr;omega
      have := (Nat.div_lt_iff_lt_mul hp.pos).mp he
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have he2 : 2 ≤ 6*n/p := by unfold a at ha h;omega
    have hle := (Nat.le_div_iff_mul_le hp.pos).mp he2
    have he : 6*n/p < 3 := by unfold a at ha;omega
    have := (Nat.div_lt_iff_lt_mul hp.pos).mp he
    rintro ⟨k,hk⟩
    have hk' : k < 2 := lt_of_mul_lt_mul_left (show p*k < p*2 by omega) (Nat.zero_le p)
    interval_cases k <;> simp at hk
    omega
  have ht0 : 0 < t := by unfold t;omega
  have hu : B*t ≤ 32*n := (Nat.mul_le_mul_right _ hB).trans (by unfold t;omega)
  obtain ⟨hs,hq,_,hh,_⟩ := test_short ha
  have hz : (∑ i ∈ Icc 1 B,(z i:ℚ)) = 0 := by exact_mod_cast hq
  let w := rescale B t z
  have he := rescale_apply ht0 hu z
  refine ⟨fun v => -w v,?_,?_,?_,?_,?_⟩
  · intro v _ hv
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro j hj
    split
    · rename_i e
      have hj' : j ≤ a := by
        by_contra! h
        have hle := Nat.mul_le_mul_right t (by omega : 2 ≤ j)
        unfold t at *
        omega
      exact hs ⟨j,by omega⟩
    · rfl
  · intro v hv
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro e
    have := mem_Icc.mp hj
    exact hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt this.1 (by omega))
      ht (e.symm ▸ hv)
  · have he' : Q (32*n) w = 0 := by
      apply Int.cast_injective (α:=ℚ)
      simpa [Q,w] using (he (fun _ => 1)).trans (by simpa using hz)
    simpa [Q,sum_neg_distrib] using he'
  · intro q _
    have he' : L (32*n) q w = L B q z := by
      unfold w L
      rw [he]
      conv_rhs => rw [← add_zero (∑ i ∈ Icc 1 B,_),← zero_mul (t.factorization q:ℚ),← hz]
      rw [Finset.sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [Nat.factorization_mul (Nat.ne_of_gt (mem_Icc.mp hi).1) ht0.ne',add_apply,
        Nat.cast_add,mul_add]
    change L (32*n) q (fun v => -w v) = ((-1:ℤ):ℚ)*L B q z
    rw [← he']
    simp [L,neg_mul,sum_neg_distrib]
  · simpa [height,w] using (rescale_height ht0 hu z).trans hh


end
end Moments.Exceptional
