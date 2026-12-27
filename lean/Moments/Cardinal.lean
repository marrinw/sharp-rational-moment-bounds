module
public import Moments.Dyadic
@[expose] public section

/-! Cardinal polynomials on the two consecutive blocks of interpolation nodes. -/
open Finset Polynomial
namespace Moments.Grid
noncomputable section

def pick (n d : ℕ) (P : ℚ[X]) : ℚ[X] :=
  (bin d).comp P * (bin (n-d)).comp (C (n:ℚ)-P)

lemma bin_comp_deg {P : ℚ[X]} (hp : P.natDegree ≤ 1) (k : ℕ) :
    ((bin k).comp P).natDegree ≤ k := by
  rw [natDegree_comp]
  exact (Nat.mul_le_mul (bin_deg _) hp).trans (by simp)

lemma pick_deg {P : ℚ[X]} {n d : ℕ} (hd : d ≤ n) (hp : P.natDegree ≤ 1) :
    (pick n d P).natDegree ≤ n := by
  apply natDegree_mul_le.trans
  have h : (C (n:ℚ)-P).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) hp)
  exact (Nat.add_le_add (bin_comp_deg hp _) (bin_comp_deg h _)).trans (by omega)

lemma pick_eval {n d i : ℕ} (hd : d ≤ n) (hi : i ≤ n)
    {P : ℚ[X]} {x : ℚ} (h : P.eval x = i) :
    (pick n d P).eval x = if i=d then 1 else 0 := by
  simp only [pick,eval_mul,eval_comp,eval_sub,eval_C,h,← Nat.cast_sub hi,bin_nat]
  split
  · subst i;simp
  rename_i hne
  rcases lt_or_gt_of_ne hne with he|he
  · simp [Nat.choose_eq_zero_of_lt he]
  · simp [Nat.choose_eq_zero_of_lt (show n-i < n-d by omega)]

def upper (m : ℕ) : ℚ[X] := X - C ((↑(m/2:ℕ):ℚ)+1)
def double : ℚ[X] := C 2 * X

def row (m d : ℕ) : ℚ[X] :=
  if 2*d ≤ m then pick m (2*d) double * (bin (m-m/2)).comp (upper m)
  else (bin (m+1)).comp double * pick (m-m/2-1) (d-m/2-1) (upper m)

lemma row_deg {m d : ℕ} (hd : d ≤ m) : (row m d).natDegree ≤ order m - 2 := by
  have h1 : double.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X.le
  have h2 : (upper m).natDegree ≤ 1 := (natDegree_X_sub_C _).le
  unfold row order
  split
  · rename_i h
    exact natDegree_mul_le.trans
      ((Nat.add_le_add (pick_deg h h1) (bin_comp_deg h2 _)).trans (by omega))
  · exact natDegree_mul_le.trans
      ((Nat.add_le_add (bin_comp_deg h1 _) (pick_deg (by omega) h2)).trans (by omega))

lemma row_lower {m d i : ℕ} (_hd : d ≤ m) (hi : i ≤ m) :
    (row m d).eval ((i:ℚ)/2) =
    if i=2*d then (bin (m-m/2)).eval ((i:ℚ)/2 - (↑(m/2:ℕ)+1)) else 0 := by
  have h : double.eval ((i:ℚ)/2) = ↑i := by simp [double];ring
  unfold row
  split
  · rename_i hle
    rw [eval_mul,pick_eval hle hi h,eval_comp,upper,eval_sub,eval_X,eval_C]
    simp [ite_mul]
  · rw [eval_mul,eval_comp,h,bin_nat,Nat.choose_eq_zero_of_lt (by omega : i < m+1),
      Nat.cast_zero,zero_mul,ite_eq_right (by omega)]

lemma row_upper {m d i : ℕ} (hd : d ≤ m) (hi : i ≤ m) (hg : m < 2*i) :
    (row m d).eval (i:ℚ) = if i=d then (↑((2*i).choose (m+1)):ℚ) else 0 := by
  have h : (upper m).eval (i:ℚ) = ↑(i-m/2-1:ℕ) := by
    rw [upper,eval_sub,eval_C,eval_X,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold row
  split
  · rw [eval_mul,eval_comp,h,bin_nat,Nat.choose_eq_zero_of_lt (by omega : i-m/2-1 < m-m/2),
      Nat.cast_zero,mul_zero,ite_eq_right (by omega)]
  · rw [eval_mul,pick_eval (by omega) (by omega) h,eval_comp,
      show double.eval (i:ℚ) = ↑(2*i:ℕ) by simp [double],bin_nat]
    simp [mul_ite,show (i-m/2-1 = d-m/2-1) ↔ i = d by omega]

def normal (m d : ℕ) : ℤ :=
  if 2*d ≤ m then (-1)^(m-m/2) * ↑((m-d).choose (m-m/2))
  else ↑((2*d).choose (m+1))

lemma row_int {m d i : ℕ} (hd : d ≤ m) (hi : i ≤ m) :
    (row m d).eval (i:ℚ) = if i=d then (normal m d:ℚ) else 0 := by
  by_cases h : 2*i ≤ m
  · have e := row_lower hd h
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℚ) ≠ 0)] at e
    simp only [show (2*i=2*d) ↔ i=d by omega] at e
    rw [e]
    split
    · subst i
      rw [show (d:ℚ) - (↑(m/2:ℕ)+1) = -↑(m/2-d:ℕ)-1 by
        rw [Nat.cast_sub (by omega)];ring,bin_neg,show m/2-d+(m-m/2) = m-d by omega]
      simp [normal,h]
    · rfl
  rw [row_upper hd hi (by omega)]
  split
  · subst i;simp [normal,h]
  · rfl

lemma normal_dvd {m d : ℕ} (hd : d ≤ m) :
    normal m d ∣ ((2*m).lcmUpto:ℤ) := by
  unfold normal
  split
  · rw [← Int.natAbs_dvd_natAbs]
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,Int.natAbs_natCast]
    exact ((Chebyshev.choose_dvd_lcmUpto (by omega)).trans
      (Nat.lcmUpto_dvd_lcmUpto (by omega)))
  · exact Int.natCast_dvd_natCast.mpr ((Chebyshev.choose_dvd_lcmUpto (by omega)).trans
      (Nat.lcmUpto_dvd_lcmUpto (by omega)))

def Small (u : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (z:ℚ) = x ∧ |z| ≤ 2^u

lemma Small.mul {a b : ℕ} {x y : ℚ} (hx : Small a x) (hy : Small b y) :
    Small (a+b) (x*y) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨w,rfl,hw⟩ := hy
  exact ⟨z*w,by simp,by rw [abs_mul,pow_add];gcongr⟩

lemma small_bin {a b k u : ℕ} (ha : a ≤ u) (hb : b ≤ u) (hk : k ≤ u) :
    Small (2*u) ((bin k).eval ((a:ℚ)-b)) := by
  by_cases h : b ≤ a
  · rw [← Nat.cast_sub h,bin_nat]
    refine ⟨↑((a-b).choose k),by simp,?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast (Nat.choose_le_two_pow (a-b) k).trans
      (pow_le_pow_right₀ (by decide) (show a-b ≤ 2*u by omega))
  rw [show (a:ℚ)-b = -↑(b-a-1:ℕ)-1 by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring,bin_neg]
  refine ⟨(-1)^k * ↑((b-a-1+k).choose k),by push_cast;rfl,?_⟩
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact_mod_cast (Nat.choose_le_two_pow (b-a-1+k) k).trans
    (pow_le_pow_right₀ (by decide) (show b-a-1+k ≤ 2*u by omega))

lemma row_bound {m d u t : ℕ} (hd : d ≤ m) (ht : m < t) (hu : 2*t ≤ u) :
    Small (6*u) ((row m d).eval t) := by
  have h : double.eval (t:ℚ) = ↑(2*t:ℕ) := by simp [double]
  have g : (upper m).eval (t:ℚ) = ↑(t-m/2-1:ℕ) := by
    rw [upper,eval_sub,eval_X,eval_C,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  have hb (x k : ℕ) (hx : x ≤ u) (hk : k ≤ u) : Small (2*u) ((bin k).eval x) := by
    simpa using small_bin hx (Nat.zero_le u) hk
  unfold row
  split
  · simp only [pick,eval_mul,eval_comp,eval_sub,eval_C,h,g]
    rw [show 6*u=2*u+2*u+2*u by omega]
    exact ((hb _ _ (by omega) (by omega)).mul
      (small_bin (by omega) (by omega) (by omega))).mul (hb _ _ (by omega) (by omega))
  · simp only [pick,eval_mul,eval_comp,eval_sub,eval_C,h,g]
    rw [show 6*u=2*u+(2*u+2*u) by omega]
    exact (hb _ _ (by omega) (by omega)).mul ((hb _ _ (by omega) (by omega)).mul
      (small_bin (by omega) (by omega) (by omega)))


end
end Moments.Grid
