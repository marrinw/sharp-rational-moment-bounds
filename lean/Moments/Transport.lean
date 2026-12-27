module
public import Moments.Columns
@[expose] public section
open Finset
namespace Moments.Grid
noncomputable section

structure Data (u m : ℕ) (w : Vec) (f : ℚ → ℚ) : Prop where
  eqn : ∀ i ≤ m, f i - f ((i:ℚ)/2)/2 = S u i w
  free : ∀ i : ℕ, f ((i:ℚ)+1/2) = 0

lemma data_exists (u m : ℕ) (w : Vec) : ∃ f, Data u m w f := by
  obtain ⟨f,h,g⟩ := prescribe m (fun i => S u i w) (fun _ => 0)
  exact ⟨f,h,g⟩

lemma S_control {u m : ℕ} {w : Vec} (hs : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0)
    {i : ℕ} (hi : i ≤ m) :
    (S u i w).den ∣ u.lcmUpto ∧ |S u i w| ≤ (height u w:ℚ) := by
  constructor
  · apply den_sum
    intro v hv
    by_cases h : v ≤ m
    · simp [hs v hv h]
    have hv' := mem_Icc.mp hv
    rw [← Nat.cast_sub (by omega : i ≤ v)]
    exact (den_div _ _).trans (dvd_lcm (f:=id) (mem_Icc.mpr ⟨by omega,by omega⟩))
  · unfold height S
    rw [Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
    by_cases h : v ≤ m
    · simp [hs v hv h]
    rw [abs_div,Int.cast_abs]
    have h1 : (i:ℚ)+1 ≤ v := by exact_mod_cast (show i+1 ≤ v by omega)
    exact div_le_self (abs_nonneg _) (by linarith [le_abs_self ((v:ℚ)-i)])

lemma half_cases (i : ℕ) :
    (i:ℚ)/2 = ↑(i/2:ℕ) ∨ (i:ℚ)/2 = ↑(i/2:ℕ)+1/2 := by
  by_cases he : i%2=0
  · left
    have h : (i:ℚ) = 2*((i/2:ℕ):ℚ) := by exact_mod_cast (show i = 2*(i/2) by omega)
    linarith
  · right
    have h : (i:ℚ) = 2*((i/2:ℕ):ℚ)+1 := by exact_mod_cast (show i = 2*(i/2)+1 by omega)
    linarith

lemma Data.control {u m : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hs : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0) {i : ℕ} (hi : i ≤ m) :
    (f i).den ∣ 2^i * u.lcmUpto ∧ |f i| ≤ 2*(height u w:ℚ) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨hd,hb⟩ := S_control hs hi
    have he := h.eqn i hi
    have hn := (abs_nonneg _).trans hb
    by_cases hz : i = 0
    · subst i
      simp only [Nat.cast_zero,zero_div] at he ⊢
      rw [show f 0 = 2 * S u 0 w by linarith,abs_mul,pow_zero,one_mul]
      exact ⟨(Rat.mul_den_dvd _ _).trans (by simpa using hd),by norm_num;linarith⟩
    have hdiv : (S u i w).den ∣ 2^i * u.lcmUpto := dvd_mul_of_dvd_right hd _
    rw [show f i = S u i w + f ((i:ℚ)/2)/2 by linarith]
    rcases half_cases i with hg|hg
    · rw [hg]
      obtain ⟨ha,hb'⟩ := ih (i/2) (by omega) (by omega)
      constructor
      · apply (Rat.add_den_dvd_lcm _ _).trans
        apply Nat.lcm_dvd hdiv
        rw [div_eq_mul_one_div]
        have h2 : ((1:ℚ)/2).den ∣ 2 := by simp
        apply (Rat.mul_den_dvd _ _).trans
        apply (Nat.mul_dvd_mul ha h2).trans
        rw [mul_right_comm,← pow_succ]
        exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) dvd_rfl
      · apply (abs_add_le _ _).trans
        rw [abs_div,abs_of_pos (by norm_num : (0:ℚ)<2)]
        linarith
    · rw [hg,h.free,zero_div,add_zero]
      exact ⟨hdiv,by linarith⟩

lemma normal_ne {m d : ℕ} (hd : d ≤ m) : normal m d ≠ 0 := by
  intro hz
  have h := normal_dvd hd
  rw [hz,zero_dvd_iff] at h
  exact Nat.lcmUpto_ne_zero _ (by exact_mod_cast h)

def factor (m q d : ℕ) (f : ℚ → ℚ) :=
  (kernel (order m) (m+1-d):ℚ)*f d * (1/((q:ℚ)-d)) * (1/(normal m d:ℚ))

lemma factor_eq {m q d : ℕ} (hd : d ≤ m) (hq : m < q) (f : ℚ → ℚ) :
    diagonal m d q * factor m q d f = f d := by
  have he : (q:ℚ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ d))
  have hn : (normal m d:ℚ) ≠ 0 := by exact_mod_cast normal_ne hd
  rw [factor,← mul_assoc,← mul_assoc,← mul_assoc,diagonal_eq hd]
  field_simp

def budget (u : ℕ) := 2^u * u.lcmUpto^3

lemma Data.factor_control {u m q : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hs : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0) (hq : m < q) (hq' : q ≤ u)
    (hu : 2*(m+1+order m) ≤ u) {d : ℕ} (hd : d ≤ m) :
    (factor m q d f).den ∣ budget u ∧
    |factor m q d f| ≤ 2^(2*u)*(2*(height u w:ℚ)) := by
  obtain ⟨ha,hb⟩ := h.control hs hd
  unfold factor
  constructor
  · have h1 : ((1:ℚ)/((q:ℚ)-d)).den ∣ u.lcmUpto := by
      rw [← Nat.cast_sub (by omega : d ≤ q)]
      simpa using (den_div 1 (q-d)).trans
        (show q-d ∣ u.lcmUpto from dvd_lcm (f:=id) (mem_Icc.mpr ⟨by omega,by omega⟩))
    have h2 : ((1:ℚ)/(normal m d:ℚ)).den ∣ u.lcmUpto := by
      have hh := (Rat.den_dvd 1 (normal m d)).trans ((normal_dvd hd).trans
        (Int.natCast_dvd_natCast.mpr (Nat.lcmUpto_dvd_lcmUpto (by omega : 2*m ≤ u))))
      rw [Rat.divInt_eq_div,Int.cast_one] at hh
      exact Int.natCast_dvd_natCast.mp hh
    rw [budget,show 2^u*u.lcmUpto^3 = 1*(2^u*u.lcmUpto)*u.lcmUpto*u.lcmUpto by ring]
    apply (Rat.mul_den_dvd _ _).trans
    refine Nat.mul_dvd_mul ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul
      ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (by simp) ?_)) h1)) h2
    exact ha.trans (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) dvd_rfl)
  · have hn : (1:ℚ) ≤ |(normal m d:ℚ)| := by exact_mod_cast Int.one_le_abs (normal_ne hd)
    have h1 : (d:ℚ)+1 ≤ q := by exact_mod_cast (show d+1 ≤ q by omega)
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,abs_div,abs_div]
    apply (div_le_self (div_nonneg (abs_nonneg _) (abs_nonneg _)) hn).trans
    apply (div_le_self (abs_nonneg _) (show (1:ℚ) ≤ |(q:ℚ)-d| by linarith [le_abs_self ((q:ℚ)-d)])).trans
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast kernel_bound (by omega : m+1-d+order m ≤ u)) hb
      (abs_nonneg _) (by positivity)

def clearing (m q : ℕ) (f : ℚ → ℚ) :=
  (range (m+1)).lcm fun d => (factor m q d f).den

lemma clearing_pos (m q : ℕ) (f : ℚ → ℚ) : 0 < clearing m q f := by
  unfold clearing
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)

lemma Data.clear {u m q : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    (hs : ∀ v ∈ Icc 1 u, v ≤ m → w v = 0) (hq : m < q) (hq' : q ≤ u)
    (hu : 2*(m+1+order m) ≤ u) :
    clearing m q f ≤ budget u ∧ ∃ z : ℕ → ℤ, ∀ d ∈ range (m+1),
      diagonal m d q * (z d:ℚ) = clearing m q f * f d ∧
      (z d:ℚ) = clearing m q f * factor m q d f ∧
      |z d| ≤ (budget u:ℤ)*(2^(2*u)*(2*height u w)) := by
  let D := clearing m q f
  let c := fun d => factor m q d f
  have hD : D ≤ budget u := by
    have h0 := Nat.lcmUpto_pos u
    apply Nat.le_of_dvd (by unfold budget;positivity)
    exact lcm_dvd fun d hd => (h.factor_control hs hq hq' hu (Nat.le_of_lt_succ (mem_range.mp hd))).1
  refine ⟨hD,fun d => ((D/(c d).den:ℕ):ℤ)*(c d).num,fun d hd => ?_⟩
  have hl := Nat.le_of_lt_succ (mem_range.mp hd)
  have hdiv : (c d).den ∣ D := Finset.dvd_lcm (f:=fun j => (c j).den) hd
  have he : (((((D/(c d).den:ℕ):ℤ)*(c d).num):ℤ):ℚ) = D * c d := by
    rw [Int.cast_mul,Int.cast_natCast]
    conv_rhs => lhs; rw [← Nat.div_mul_cancel hdiv, Nat.cast_mul]
    rw [mul_assoc, Rat.den_mul_eq_num]
  constructor
  · rw [he,mul_left_comm,factor_eq hl hq]
  · refine ⟨he,?_⟩
    apply (Int.cast_le (R:=ℚ)).mp
    rw [Int.cast_abs,he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    exact mul_le_mul (by exact_mod_cast hD) (h.factor_control hs hq hq' hu hl).2
      (abs_nonneg _) (by positivity)

lemma reconstruct {u m q : ℕ} {w : Vec} {f : ℚ → ℚ} (h : Data u m w f)
    {z : ℕ → ℤ} (hz : ∀ d ∈ range (m+1),
      diagonal m d q * (z d:ℚ) = clearing m q f * f d)
    {x : ℚ} (hx : x ∈ nodes m) :
    (∑ d ∈ range (m+1), (if x = d then diagonal m d q else 0)*(z d:ℚ)) =
      clearing m q f * f x := by
  rcases mem_union.mp hx with hi|hi <;> obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
  · simp [ite_mul,hii,hz i hii]
  · rw [h.free,mul_zero]
    refine sum_eq_zero fun d _ => ?_
    have hn : (i:ℚ)+1/2 ≠ d := by
      intro e
      have : 2*i+1 = 2*d := by
        exact_mod_cast (show 2*(i:ℚ)+1 = 2*d by linarith)
      omega
    rw [ite_eq_right hn,zero_mul]


end
end Moments.Grid
