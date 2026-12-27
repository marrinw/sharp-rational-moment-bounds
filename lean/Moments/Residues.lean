module
public import Moments.PrimeFactors
public import Mathlib.Data.ZMod.Basic
@[expose] public section
open Finset
namespace Moments
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- Simultaneous evaluation over the rationals and the residue field. -/
def Red (x : ℚ) (z : ZMod p) : Prop :=
  ∃ a b : ℤ, (b:ZMod p) ≠ 0 ∧ x * b = a ∧ z * b = a

namespace Red
variable {x y : ℚ} {z t : ZMod p}

lemma int (a : ℤ) : Red (a:ℚ) (a:ZMod p) := ⟨a,1,by simp⟩
lemma zero : Red 0 (0:ZMod p) := by simpa using int (p:=p) 0
lemma one : Red 1 (1:ZMod p) := by simpa using int (p:=p) 1

lemma add (h : Red x z) (g : Red y t) : Red (x+y) (z+t) := by
  obtain ⟨a,b,hb,hx,hz⟩ := h
  obtain ⟨c,d,hd,hy,ht⟩ := g
  refine ⟨a*d+c*b,b*d,by rw [Int.cast_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    rw [← hx,← hy];ring
  · push_cast
    rw [← hz,← ht];ring

lemma sub (h : Red x z) (g : Red y t) : Red (x-y) (z-t) := by
  obtain ⟨a,b,hb,hx,hz⟩ := h
  obtain ⟨c,d,hd,hy,ht⟩ := g
  refine ⟨a*d-c*b,b*d,by rw [Int.cast_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    rw [← hx,← hy];ring
  · push_cast
    rw [← hz,← ht];ring

lemma mul (h : Red x z) (g : Red y t) : Red (x*y) (z*t) := by
  obtain ⟨a,b,hb,hx,hz⟩ := h
  obtain ⟨c,d,hd,hy,ht⟩ := g
  refine ⟨a*c,b*d,by rw [Int.cast_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    rw [← hx,← hy];ring
  · push_cast
    rw [← hz,← ht];ring

lemma div (h : Red x z) (g : Red y t) (ht : t ≠ 0) : Red (x/y) (z/t) := by
  obtain ⟨a,b,hb,hx,hz⟩ := h
  obtain ⟨c,d,hd,hy,ht'⟩ := g
  have hc : (c:ZMod p) ≠ 0 := ht' ▸ mul_ne_zero ht hd
  have hn : c ≠ 0 := by intro h;apply hc;rw [h,Int.cast_zero]
  have hy0 : y ≠ 0 := by intro h;rw [h,zero_mul,eq_comm,Int.cast_eq_zero] at hy;contradiction
  refine ⟨a*d,b*c,by rw [Int.cast_mul];exact mul_ne_zero hb hc,?_,?_⟩
  · push_cast
    rw [← hx,← hy];field_simp
  · push_cast
    rw [← hz,← ht'];field_simp

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} {g : ι → ZMod p}
    (h : ∀ i ∈ s, Red (f i) (g i)) :
    Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (p:=p))
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma integral (h : Red x z) : Local p x := by
  obtain ⟨a,b,hb,hx,_⟩ := h
  have hd : ¬ (p:ℤ) ∣ b := fun e => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e)
  have hb0 : b ≠ 0 := by intro e;apply hb;rw [e,Int.cast_zero]
  rw [(eq_div_iff (by exact_mod_cast hb0 : (b:ℚ) ≠ 0)).mpr hx]
  exact Grid.local_rat _ _ hd

lemma divisible (h : Red x (0:ZMod p)) : Local p (x/(p:ℚ)) := by
  obtain ⟨a,b,hb,hx,ha⟩ := h
  have hd : ¬ (p:ℤ) ∣ b := fun e => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e)
  rw [zero_mul,eq_comm] at ha
  obtain ⟨c,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by intro e;apply hb;rw [e,Int.cast_zero])
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [(eq_div_iff hb0).mpr hx,Int.cast_mul,Int.cast_natCast,div_right_comm,
    mul_div_cancel_left₀ _ hp0]
  exact Grid.local_rat _ _ hd

lemma unit (h : Red x z) (hz : z ≠ 0) : ¬ p ∣ x.num.natAbs := by
  obtain ⟨a,b,hb,hx,ha⟩ := h
  have he : x.num * b = a * x.den := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num,mul_right_comm,hx]
  have hn := (show Red x z from ⟨a,b,hb,hx,ha⟩).integral
  intro h
  have hd := dvd_mul_of_dvd_left h b.natAbs
  rw [← Int.natAbs_mul,he,Int.natAbs_mul,Int.natAbs_natCast] at hd
  have hv := ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right hn
  have he' : (a:ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natAbs_dvd_natAbs.mp (by simpa using hv))
  exact mul_ne_zero hz hb (ha.trans he')
end Red
end
end Moments
