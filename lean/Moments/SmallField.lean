module
public import Moments.Potential
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma num_ne (h : 315 < p) (k : ℕ) (hk : 0 < k) (hle : k ≤ 315) : (k:ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk (by omega)

/- The fixed, small Cauchy systems of Section 6. Each linear combination
   is checked by clearing its denominators in the residue field. -/
lemma const_low (h : 315 < p) (X R D : ZMod p)
    (h0 : (R/2) - (X/1) = D)
    (h1 : (R/4) - (X/2) = D) : D=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  linear_combination (norm := (field_simp; ring)) (1) * h0 + (-2) * h1

lemma const_high (h : 315 < p) (X R D : ZMod p)
    (h0 : (R/3) - (X/1) = D)
    (h1 : (R/5) - (X/2) = D)
    (h2 : (R/7) - (X/3) = D) : D=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  linear_combination (norm := (field_simp; ring)) (-3/4) * h0 + (5) * h1 + (-21/4) * h2

lemma const_two (h : 315 < p) (X Y R S D : ZMod p)
    (h0 : (R/4 + S/3) - (X/2 + Y/1) = D)
    (h1 : (R/6 + S/5) - (X/3 + Y/2) = D)
    (h2 : (R/8 + S/7) - (X/4 + Y/3) = D)
    (h3 : (R/10 + S/9) - (X/5 + Y/4) = D) : D=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  have n6 : (6:ZMod p) ≠ 0 := num_ne h 6 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  have n8 : (8:ZMod p) ≠ 0 := num_ne h 8 (by decide) (by decide)
  have n9 : (9:ZMod p) ≠ 0 := num_ne h 9 (by decide) (by decide)
  have n10 : (10:ZMod p) ≠ 0 := num_ne h 10 (by decide) (by decide)
  linear_combination (norm := (field_simp; ring)) (1/2) * h0 + (-15/2) * h1 + (21) * h2 + (-15) * h3

lemma wrap_one (h : 315 < p) (X R : ZMod p)
    (h0 : (R/3) - (X/1) = 0)
    (h1 : (R/5) - (X/2) = 0) : X=0 ∧ R=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  refine ⟨?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (-6) * h0 + (10) * h1
  · linear_combination (norm := (field_simp; ring)) (-15) * h0 + (30) * h1

lemma wrap_three (h : 315 < p) (X R : ZMod p)
    (h0 : (R/7) - (X/2) = 0)
    (h1 : (R/10) - (X/3) = 0) : X=0 ∧ R=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  have n10 : (10:ZMod p) ≠ 0 := num_ne h 10 (by decide) (by decide)
  refine ⟨?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (-42) * h0 + (60) * h1
  · linear_combination (norm := (field_simp; ring)) (-140) * h0 + (210) * h1

lemma wrap_shift (h : 315 < p) (Y R : ZMod p)
    (h0 : (R/7) - (Y/1) = 0)
    (h1 : (R/10) - (Y/2) = 0) : Y=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  have n10 : (10:ZMod p) ≠ 0 := num_ne h 10 (by decide) (by decide)
  linear_combination (norm := (field_simp; ring)) (-7/2) * h0 + (5) * h1

lemma even_two (h : 315 < p) (X Y R S : ZMod p)
    (h0 : (R/4 + S/3) - (X/2 + Y/1) = 0)
    (h1 : (R/6 + S/5) - (X/3 + Y/2) = 0)
    (h2 : (R/8 + S/7) - (X/4 + Y/3) = 0) : Y=0 ∧ S=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  have n6 : (6:ZMod p) ≠ 0 := num_ne h 6 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  have n8 : (8:ZMod p) ≠ 0 := num_ne h 8 (by decide) (by decide)
  refine ⟨?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (-18) * h0 + (90) * h1 + (-84) * h2
  · linear_combination (norm := (field_simp; ring)) (-105) * h0 + (630) * h1 + (-630) * h2

lemma odd_two (h : 315 < p) (X Y R S : ZMod p)
    (h0 : (R/5 + S/4) - (X/2 + Y/1) = 0)
    (h1 : (R/7 + S/6) - (X/3 + Y/2) = 0)
    (h2 : (R/9 + S/8) - (X/4 + Y/3) = 0) : Y=0 ∧ R=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  have n6 : (6:ZMod p) ≠ 0 := num_ne h 6 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  have n8 : (8:ZMod p) ≠ 0 := num_ne h 8 (by decide) (by decide)
  have n9 : (9:ZMod p) ≠ 0 := num_ne h 9 (by decide) (by decide)
  refine ⟨?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (-10) * h0 + (42) * h1 + (-36) * h2
  · linear_combination (norm := (field_simp; ring)) (105) * h0 + (-630) * h1 + (630) * h2

lemma even_one (h : 315 < p) (X Y R : ZMod p)
    (h0 : (R/4) - (X/2 + Y/1) = 0)
    (h1 : (R/6) - (X/3 + Y/2) = 0) : Y=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n6 : (6:ZMod p) ≠ 0 := num_ne h 6 (by decide) (by decide)
  linear_combination (norm := (field_simp; ring)) (-4) * h0 + (6) * h1

lemma wrap_pair (h : 315 < p) (X R S : ZMod p)
    (h0 : (R/3 + S/2) - (X/1) = 0)
    (h1 : (R/5 + S/4) - (X/2) = 0) : R=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  linear_combination (norm := (field_simp; ring)) (-15) * h0 + (30) * h1

lemma kill_one (h : 315 < p) (Y R : ZMod p)
    (h0 : (R/5) - (Y/1) = 0)
    (h1 : (R/7) - (Y/2) = 0) : Y=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  linear_combination (norm := (field_simp; ring)) (-10/3) * h0 + (14/3) * h1

lemma zero25 (h : 315 < p) (X Y : ZMod p)
    (h0 : (0) - (X/2 + Y/1) = 0)
    (h1 : (0) - (X/5 + Y/4) = 0) : X=0 ∧ Y=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  refine ⟨?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (10/3) * h0 + (-40/3) * h1
  · linear_combination (norm := (field_simp; ring)) (-8/3) * h0 + (20/3) * h1

lemma zero24 (h : 315 < p) (X Y : ZMod p)
    (h0 : (0) - (X/2 + Y/1) = 0)
    (h1 : (0) - (X/4 + Y/3) = 0) : X=0 ∧ Y=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  refine ⟨?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (4) * h0 + (-12) * h1
  · linear_combination (norm := (field_simp; ring)) (-3) * h0 + (6) * h1

lemma zero23 (h : 315 < p) (X Y : ZMod p)
    (h0 : (0) - (X/2 + Y/1) = 0)
    (h1 : (0) - (X/3 + Y/2) = 0) : X=0 ∧ Y=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  refine ⟨?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (6) * h0 + (-12) * h1
  · linear_combination (norm := (field_simp; ring)) (-4) * h0 + (6) * h1

lemma zero579 (h : 315 < p) (X Y Z : ZMod p)
    (h0 : (0) - (X/5 + Y/4 + Z/3) = 0)
    (h1 : (0) - (X/7 + Y/6 + Z/5) = 0)
    (h2 : (0) - (X/9 + Y/8 + Z/7) = 0) : X=0 ∧ Y=0 ∧ Z=0 := by
  have n2 : (2:ZMod p) ≠ 0 := num_ne h 2 (by decide) (by decide)
  have n3 : (3:ZMod p) ≠ 0 := num_ne h 3 (by decide) (by decide)
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  have n6 : (6:ZMod p) ≠ 0 := num_ne h 6 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  have n8 : (8:ZMod p) ≠ 0 := num_ne h 8 (by decide) (by decide)
  have n9 : (9:ZMod p) ≠ 0 := num_ne h 9 (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (-945/4) * h0 + (4725/4) * h1 + (-2205/2) * h2
  · linear_combination (norm := (field_simp; ring)) (360) * h0 + (-1680) * h1 + (1512) * h2
  · linear_combination (norm := (field_simp; ring)) (-525/4) * h0 + (2205/4) * h1 + (-945/2) * h2

lemma zero6810 (h : 315 < p) (X Y Z : ZMod p)
    (h0 : (0) - (X/6 + Y/5 + Z/4) = 0)
    (h1 : (0) - (X/8 + Y/7 + Z/6) = 0)
    (h2 : (0) - (X/10 + Y/9 + Z/8) = 0) : X=0 ∧ Y=0 ∧ Z=0 := by
  have n4 : (4:ZMod p) ≠ 0 := num_ne h 4 (by decide) (by decide)
  have n5 : (5:ZMod p) ≠ 0 := num_ne h 5 (by decide) (by decide)
  have n6 : (6:ZMod p) ≠ 0 := num_ne h 6 (by decide) (by decide)
  have n7 : (7:ZMod p) ≠ 0 := num_ne h 7 (by decide) (by decide)
  have n8 : (8:ZMod p) ≠ 0 := num_ne h 8 (by decide) (by decide)
  have n9 : (9:ZMod p) ≠ 0 := num_ne h 9 (by decide) (by decide)
  have n10 : (10:ZMod p) ≠ 0 := num_ne h 10 (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) (-600) * h0 + (2520) * h1 + (-2160) * h2
  · linear_combination (norm := (field_simp; ring)) (945) * h0 + (-3780) * h1 + (3150) * h2
  · linear_combination (norm := (field_simp; ring)) (-360) * h0 + (1344) * h1 + (-1080) * h2


end
end Moments.Exceptional
