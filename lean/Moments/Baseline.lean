module
public import Moments.Logarithms
public import Moments.Scaling

@[expose] public section
open Finset Real Filter Topology
namespace Moments
noncomputable section

/-- Keep the three linear functionals explicit during synthesis. -/
def Rep (u : ℕ) (s : ℚ) (l : ℝ) (j : ℚ) : Prop :=
  ∃ w, S u 0 w = s ∧ realLog u w = l ∧ J u w = j

lemma atom {u n : ℕ} (hn : 1 ≤ n) (hu : n ≤ u) :
    Rep u (1/n) (log n) (1/(n:ℚ)^2) := by
  have h : n ∈ Icc 1 u := mem_Icc.mpr ⟨hn,hu⟩
  refine ⟨fun i => if n=i then 1 else 0, ?_, ?_, ?_⟩ <;>
    simp [S,realLog,J,ite_div,ite_mul,h]

lemma Rep.add {u : ℕ} {s t x y : ℚ} {l k : ℝ} (a : Rep u s l x) (b : Rep u t k y) :
    Rep u (s+t) (l+k) (x+y) := by
  obtain ⟨v,rfl,rfl,rfl⟩ := a
  obtain ⟨w,rfl,rfl,rfl⟩ := b
  exact ⟨fun i => v i + w i, by simp [S,add_div,sum_add_distrib],
    by simp [realLog,add_mul,sum_add_distrib],by simp [J,add_div,sum_add_distrib]⟩

lemma Rep.scale {u : ℕ} {s x : ℚ} {l : ℝ} (a : Rep u s l x) (z : ℤ) :
    Rep u (z*s) (z*l) (z*x) := by
  obtain ⟨v,rfl,rfl,rfl⟩ := a
  refine ⟨fun i => z * v i,?_,?_,?_⟩ <;>
    simp [S,J,realLog,mul_div_assoc,mul_assoc,mul_sum]

lemma triple_row {u n : ℕ} (hn : 0 < n) (h : 3*n ≤ u) :
    Rep u 0 ((-4)*log 2 + 3*log 3) (1/(3*(n:ℚ)^2)) := by
  have a := ((atom hn (by omega : n ≤ u)).add
    ((atom (by omega : 1 ≤ 2*n) (by omega : 2*n ≤ u)).scale (-4))).add
    ((atom (by omega : 1 ≤ 3*n) h).scale 3)
  have hq : (n:ℚ) ≠ 0 := by positivity
  have hr : (n:ℝ) ≠ 0 := by positivity
  push_cast at a
  rw [Real.log_mul (by norm_num) hr, Real.log_mul (by norm_num) hr] at a
  convert a using 1 <;> field_simp <;> ring

lemma unit_value {u : ℕ} (hu : 6 ≤ u) : Rep u 0 0 1 := by
  have b := ((triple_row (by decide : 0 < 1) (by omega : 3*1 ≤ u)).add
    ((triple_row (by decide : 0 < 2) (by omega : 3*2 ≤ u)).scale (-1))).scale 4
  norm_num at b
  exact b

lemma square_row {u n : ℕ} (hu : 6 ≤ u) (hn : 0 < n) (h : 3*n ≤ u) :
    Rep u 0 0 (1/(n:ℚ)^2) := by
  have a := (((triple_row hn h).add
    ((triple_row (by decide : 0 < 1) (by omega : 3*1 ≤ u)).scale (-1))).scale 3).add (unit_value hu)
  have hq : (n:ℚ) ≠ 0 := by positivity
  push_cast at a
  convert a using 1 <;> field_simp <;> ring

lemma simple_row {u n : ℕ} (hu : 6 ≤ u) (hn : 0 < n) (h : 2*n ≤ u) :
    Rep u 0 0 (3/(n:ℚ)) := by
  have v := (((atom hn (by omega : n ≤ u)).add
    ((atom (by omega : 1 ≤ 2*n) h).scale (-1))).add
    (atom (by decide : 1 ≤ 2) (by omega : 2 ≤ u))).add
    ((atom (by decide : 1 ≤ 1) (by omega : 1 ≤ u)).scale (-1))
  have a := ((v.scale (4*n)).add
    ((atom (by decide : 1 ≤ 1) (by omega : 1 ≤ u)).scale (2*n-2))).add
    ((unit_value hu).scale (n+2))
  have hq : (n:ℚ) ≠ 0 := by positivity
  have hr : (n:ℝ) ≠ 0 := by positivity
  push_cast at a
  rw [Real.log_mul (by norm_num) hr, Real.log_one] at a
  convert a using 1 <;> field_simp <;> ring

lemma Rep.bez {u d : ℕ} {b : ℤ} (hd : 0 < d) (hb : IsCoprime b (d:ℤ))
    (h : Rep u 0 0 (b/(d:ℚ))) (hu : 6 ≤ u) : Rep u 0 0 (1/(d:ℚ)) := by
  obtain ⟨r,t,he⟩ := hb
  have hh := (h.scale r).add ((unit_value hu).scale t)
  have eq : (r:ℚ)*b+t*(d:ℚ)=1 := by exact_mod_cast he
  convert hh using 1 <;> simp
  field_simp
  linear_combination -eq

lemma combine {u k d : ℕ} (hk : 0 < k) (hd : 0 < d) (hkd : k.Coprime d)
    (h1 : Rep u 0 0 (1/(k:ℚ))) (h2 : Rep u 0 0 (1/(d:ℚ))) :
    Rep u 0 0 (1/((k*d:ℕ):ℚ)) := by
  obtain ⟨r,t,he⟩ := hkd.isCoprime
  have eq : (r:ℚ)*k+t*(d:ℚ)=1 := by exact_mod_cast he
  have hh := (h2.scale r).add (h1.scale t)
  convert hh using 1 <;> simp
  field_simp
  linear_combination -eq

lemma products {u : ℕ} (hu : 6 ≤ u) {s : Finset ℕ} {e : ℕ → ℕ}
    (hp : ∀ p ∈ s, Nat.Prime p)
    (ha : ∀ p ∈ s, Rep u 0 0 (1/((p^(e p):ℕ):ℚ))) :
    Rep u 0 0 (1/((∏ p ∈ s, p^(e p) : ℕ):ℚ)) := by
  induction s using Finset.induction_on with
  | empty => simpa using unit_value hu
  | @insert p s hps ih =>
    have pp := hp p (by simp)
    have hq : ∀ q ∈ s, Nat.Prime q := fun q h => hp q (mem_insert_of_mem h)
    rw [Finset.prod_insert hps]
    refine combine (pow_pos pp.pos _) (prod_pos fun q h => pow_pos (hq q h).pos _) ?_
      (ha p (by simp)) (ih hq (fun q h => ha q (mem_insert_of_mem h)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q h
    exact (((Nat.coprime_primes pp (hq q h)).mpr (by rintro rfl; contradiction)).pow_left _).pow_right _

lemma baseline_value {u x} (h : Rep u 0 0 x) :
    ∃ w, Admissible u 0 w ∧ J u w = x := by
  obtain ⟨w,hs,hl,hj⟩ := h
  exact ⟨w, ⟨fun v hv h0 => by have := (mem_Icc.mp hv).1; omega,
    fun i hi => by simpa [show i = 0 by omega] using hs,(log_equations u w).mp hl⟩,hj⟩

theorem primorial_value {u : ℕ} (hu : 9 ≤ u) :
    ∃ w, Admissible u 0 w ∧ J u w = 1/(target u:ℚ) := by
  let e := fun p : ℕ => if p ≤ u/3 then 2 else 1
  have hp (p) (hi : p ∈ (u/2).primesLE) := (Nat.mem_primesLE.mp hi).2
  have eq : target u = ∏ p ∈ (u/2).primesLE, p^(e p) := by
    have sub : (u/3).primesLE = (u/2).primesLE.filter (fun p => p ≤ u/3) := by
      ext p
      simp only [Nat.mem_primesLE, mem_filter]
      grind
    rw [target,primorial_eq_prod_primesLE,primorial_eq_prod_primesLE,sub,prod_filter,← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold e
    split <;> ring
  rw [eq]
  apply baseline_value
  apply products (by omega) hp
  intro p hi
  have pp := hp p hi
  have hp2 := (Nat.mem_primesLE.mp hi).1
  unfold e
  split
  · simpa using square_row (by omega : 6 ≤ u) pp.pos (by omega)
  · have h3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) pp).mpr (by omega)
    rw [pow_one]
    exact Rep.bez pp.pos h3.isCoprime (by simpa using simple_row (by omega : 6 ≤ u) pp.pos (by omega)) (by omega)

theorem primorial_limit :
    Tendsto (fun u => log (1/(target u:ℝ)) / (u:ℝ)) atTop (𝓝 (-5/6:ℝ)) := by
  have h := ((log_floor_ratio (d:=2) (by decide)).add
    (log_floor_ratio (d:=3) (by decide))).neg
  norm_num at h
  rw [neg_div]
  refine h.congr fun n => ?_
  have a : (0:ℝ) < primorial (n/2) := by exact_mod_cast primorial_pos _
  have b : (0:ℝ) < primorial (n/3) := by exact_mod_cast primorial_pos _
  rw [target, Nat.cast_mul,one_div,log_inv,log_mul a.ne' b.ne']
  ring

end
end Moments
