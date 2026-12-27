module
public import Moments.Cardinal
public import Moments.Assembly
@[expose] public section
open Finset Polynomial
namespace Moments.Grid
noncomputable section

def kernel (r j : ℕ) : ℤ := (-1)^r * ↑((j+r).choose r) * j

lemma shifted {r j d : ℕ} (hr : 0 < r) (hd : d < j) :
    (kernel r (j-d):ℚ) * diff r j (fun t => 1/(t-d)) = 1 := by
  have he : diff r j (fun t => 1/(t-d)) = diff r (j-d) (fun t => 1/t) := by
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_sub hd.le]
    ring
  have h := reciprocal hr (Nat.sub_pos_of_lt hd)
  rw [he,kernel,Int.cast_mul,Int.cast_natCast,mul_right_comm]
  push_cast at *
  rw [h,one_div,inv_mul_cancel₀ (by exact_mod_cast (Nat.sub_pos_of_lt hd).ne')]

lemma kernel_bound {r j u : ℕ} (h : j+r ≤ u) : |kernel r j| ≤ 2^(2*u) := by
  simp only [kernel,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  have hj : j ≤ 2^u := by have := Nat.lt_two_pow_self (n:=u);omega
  exact_mod_cast (Nat.mul_le_mul (Nat.choose_le_two_pow (j+r) r) hj).trans
    (by rw [← pow_add];exact pow_le_pow_right₀ (by decide) (by omega : j+r+u ≤ 2*u))

/-- Omitting q keeps the correction away from a specified pole. -/
def mobile (m d q : ℕ) := (C (q:ℚ)-X) * row m d

lemma mobile_deg {m d : ℕ} (hd : d ≤ m) (q : ℕ) :
    (mobile m d q).natDegree < order m := by
  have h : (C (q:ℚ)-X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  apply lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add h (row_deg hd)))
  unfold order
  omega

lemma mobile_bound {m d q u i : ℕ} (hd : d ≤ m) (hq : q ≤ u)
    (hu : 2*(m+1+order m) ≤ u) (hi : i ≤ order m) :
    Small (8*u) ((weight (order m) i:ℚ)*(mobile m d q).eval ↑(m+1+i:ℕ)) := by
  have hw : Small u (weight (order m) i:ℚ) := by
    refine ⟨_,rfl,?_⟩
    simp only [weight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    exact_mod_cast (Nat.choose_le_two_pow (order m) i).trans
      (pow_le_pow_right₀ (by decide) (by omega : order m ≤ u))
  have hs : Small u ((q:ℚ)-↑(m+1+i:ℕ)) := by
    refine ⟨(q:ℤ)-↑(m+1+i:ℕ),by simp,?_⟩
    have h2 : (u:ℤ) ≤ 2^u := by exact_mod_cast (Nat.lt_two_pow_self (n:=u)).le
    exact le_trans (abs_le.mpr ⟨by omega,by omega⟩) h2
  rw [mobile,eval_mul,eval_sub,eval_C,eval_X,show 8*u=u+(u+6*u) by omega]
  exact hw.mul (hs.mul (row_bound hd (by omega) (by omega)))

def diagonal (m d q : ℕ) : ℚ :=
  ((q:ℚ)-d)*(normal m d:ℚ) * diff (order m) (m+1) (fun t => 1/(t-d))

lemma diagonal_eq {m d : ℕ} (hd : d ≤ m) (q : ℕ) :
    diagonal m d q * (kernel (order m) (m+1-d):ℚ) = ((q:ℚ)-d)*(normal m d:ℚ) := by
  rw [diagonal,mul_assoc,mul_comm _ (kernel .. : ℚ),
    shifted (by unfold order;omega) (by omega),mul_one]

lemma mobile_eval {m d : ℕ} (hd : d ≤ m) (q : ℕ) {x : ℚ}
    (hx : x ≤ m) (hz : x ≠ d → (row m d).eval x = 0) :
    diff (order m) (m+1) (fun t => (mobile m d q).eval t/(t-x)) =
      if x = d then diagonal m d q else 0 := by
  rw [cauchy (by unfold order;omega) (by push_cast;linarith) (mobile_deg hd q).le,
    mobile,eval_mul,eval_sub,eval_C,eval_X]
  split
  · subst x
    rw [row_int hd hd,ite_eq_left rfl]
    rfl
  · rename_i h
    rw [hz h,mul_zero,zero_mul]

lemma bin_dvd {p n k : ℕ} (hp : p.Prime) (hn : p ∣ n) (hk : ¬p ∣ k) :
    p ∣ n.choose k := by
  cases n with
  | zero => cases k with
    | zero => exact (hk (dvd_zero _)).elim
    | succ k => simp
  | succ n =>
    cases k with
    | zero => exact (hk (dvd_zero _)).elim
    | succ k =>
      have h := dvd_mul_of_dvd_left hn (n.choose k)
      rw [Nat.add_one_mul_choose_eq] at h
      exact (hp.dvd_mul.mp h).resolve_right hk

lemma mobile_dvd {p m d t u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : d ≤ m)
    (hnd : ¬p ∣ d) (ht : m < t) (hpt : p ∣ t) (hu : 2*t ≤ u) :
    ∃ z : ℤ, (mobile m d (m+1)).eval (t:ℚ) = z ∧ (p:ℤ) ∣ z := by
  have h : double.eval (t:ℚ) = ↑(2*t:ℕ) := by simp [double]
  have g : (upper m).eval (t:ℚ) = ↑(t-m/2-1:ℕ) := by
    rw [upper,eval_sub,eval_X,eval_C,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  have hb (x k : ℕ) (hx : x ≤ u) (hk : k ≤ u) : Small (2*u) ((bin k).eval x) := by
    simpa using small_bin hx (Nat.zero_le u) hk
  have hrow : ∃ k : ℕ, (k = 2*d ∨ k = m+1) ∧ ∃ a : ℤ,
      (row m d).eval (t:ℚ) = ((2*t).choose k:ℚ)*a := by
    unfold row
    split
    · simp only [pick,eval_mul,eval_comp,eval_sub,eval_C,h,g,mul_assoc]
      obtain ⟨a,ha,_⟩ := (small_bin (show m ≤ u by omega) hu (show m-2*d ≤ u by omega)).mul
        (hb (t-m/2-1) (m-m/2) (by omega) (by omega))
      exact ⟨2*d,Or.inl rfl,a,by rw [ha,bin_nat]⟩
    · simp only [pick,eval_mul,eval_comp,eval_sub,eval_C,h,g]
      obtain ⟨a,ha,_⟩ := (hb (t-m/2-1) (d-m/2-1) (by omega) (by omega)).mul
        (small_bin (show m-m/2-1 ≤ u by omega) (show t-m/2-1 ≤ u by omega)
          (show m-m/2-1-(d-m/2-1) ≤ u by omega))
      exact ⟨m+1,Or.inr rfl,a,by rw [ha,bin_nat]⟩
  obtain ⟨k,hk,a,ha⟩ := hrow
  refine ⟨(↑(m+1:ℕ)-(t:ℤ))*(↑((2*t).choose k)*a),?_,?_⟩
  · rw [mobile,eval_mul,eval_sub,eval_C,eval_X,ha];push_cast;rfl
  by_cases he : p ∣ k
  · rcases hk with rfl|rfl
    · exact (hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) hp2) hnd he).elim
    · exact dvd_mul_of_dvd_left (dvd_sub (by exact_mod_cast he) (by exact_mod_cast hpt)) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (Int.natCast_dvd_natCast.mpr (bin_dvd hp (dvd_mul_of_dvd_right hpt 2) he)) _) _

structure Column (u m d q : ℕ) (w : Vec) : Prop where
  support : ∀ v ≤ m, w v = 0
  mass : Q u w = 0
  logs : ∀ p, L u p w = 0
  bound : height u w ≤ 2^(10*u)
  avoid : ∀ p : ℕ, p.Prime → 2 < p → (∀ t, m < t → t ≤ m+1+order m → p ∣ t → t=q) →
    ∀ v, p ∣ v → w v = 0
  multiples : q = m+1 → ∀ p : ℕ, p.Prime → 2 < p → ¬p ∣ d → ∀ v, p ∣ v → (p:ℤ) ∣ w v
  moments : ∀ i ≤ m, S u i w =
    (if (i:ℚ)/2 = d then diagonal m d q else 0)/2 -
    (if (i:ℚ) = d then diagonal m d q else 0)

theorem column {m d q u : ℕ} (hd : d ≤ m) (hq : q ≤ u)
    (hu : 2*(m+1+order m) ≤ u) : ∃ w, Column u m d q w := by
  have hc (i : ℕ) : ∃ z : ℤ, i ≤ order m →
      (z:ℚ) = (weight (order m) i:ℚ)*(mobile m d q).eval ↑(m+1+i:ℕ) ∧ |z| ≤ 2^(8*u) := by
    by_cases hi : i ≤ order m
    · obtain ⟨z,hz⟩ := mobile_bound hd hq hu hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose c hc using hc
  have hj : 0 < m+1 := by omega
  have he (i : ℕ) (hi : i ∈ range (order m+1)) :
      (c i:ℚ) = (weight (order m) i:ℚ)*(mobile m d q).eval (↑(m+1:ℕ)+(i:ℚ)) := by
    rw [← Nat.cast_add]
    exact (hc i (Nat.le_of_lt_succ (mem_range.mp hi))).1
  refine ⟨swaps (m+1) (order m) c,fun v hv => swaps_support (by omega) hv,
    swaps_mass hj hu _,?_,?_,?_,?_,?_⟩
  · intro p
    rw [swaps_log hj hu, sum_congr rfl he,show (∑ i ∈ range (order m + 1),
        (weight (order m) i:ℚ)*(mobile m d q).eval (↑(m+1:ℕ)+(i:ℚ))) = 0 from
        annihilate (m+1) (mobile_deg hd q),zero_mul]
  · apply (swaps_height hj hu (fun i hi => (hc i hi).2)).trans
    have hr : (order m:ℤ)+1 ≤ 2^u := by
      exact_mod_cast (show order m+1 ≤ 2^u by have := Nat.lt_two_pow_self (n:=u); omega)
    apply (mul_le_mul_of_nonneg_right hr (by positivity : (0:ℤ) ≤ 2*2^(8*u))).trans
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · intro p hp hl h v hv
    apply sum_eq_zero
    intro i hi
    by_cases ht : p ∣ m+1+i
    · have heq := h (m+1+i) (by omega) (by rw [mem_range] at hi;omega) ht
      have hz : c i = 0 := by
        apply Int.cast_injective (α:=ℚ)
        rw [he i hi,← Nat.cast_add,heq]
        simp [mobile]
      simp [hz]
    have h1 : m+1+i ≠ v := fun e => ht (e.symm ▸ hv)
    have h2 : 2*(m+1+i) ≠ v := fun e =>
      ht ((hp.dvd_mul.mp (e.symm ▸ hv)).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hl))
    simp [h1,h2]
  · rintro rfl p hp hp2 hnd v hv
    apply Finset.dvd_sum
    intro i hi
    by_cases ht : p ∣ m+1+i
    · obtain ⟨a,ha,had⟩ := mobile_dvd hp hp2 hd hnd (by omega) ht
        (show 2*(m+1+i) ≤ u by rw [mem_range] at hi;omega)
      have hz : c i = weight (order m) i * a := by
        apply Int.cast_injective (α:=ℚ)
        rw [he i hi,← Nat.cast_add,ha,Int.cast_mul]
      rw [hz]
      apply dvd_sub <;> split <;> first | exact dvd_mul_of_dvd_right had _ | exact dvd_zero _
    have h1 : m+1+i ≠ v := fun e => ht (e.symm ▸ hv)
    have h2 : 2*(m+1+i) ≠ v := fun e =>
      ht ((hp.dvd_mul.mp (e.symm ▸ hv)).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hp2))
    simp [h1,h2]
  · intro i hi
    have h (x : ℚ) : poles (m+1) (order m) c x =
        diff (order m) (m+1) (fun t => (mobile m d q).eval t/(t-x)) := by
      apply sum_congr rfl
      intro j hj'
      rw [he j hj',mul_div_assoc]
    have h' : (i:ℚ) ≤ m := by exact_mod_cast hi
    rw [swaps_moment hj hu,h,h,mobile_eval hd q
      (by linarith [Nat.cast_nonneg (α:=ℚ) i] : (i:ℚ)/2 ≤ m),mobile_eval hd q h']
    · intro hn
      rw [row_int hd hi,ite_eq_right (by exact_mod_cast hn)]
    · intro hn
      rw [row_lower hd hi,ite_eq_right]
      rintro rfl
      apply hn
      push_cast
      ring


end
end Moments.Grid
