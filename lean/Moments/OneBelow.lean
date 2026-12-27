module
public import Moments.OneAbove
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {f : Form p} {x y : ℕ}
variable (h : System n p f) (hf : Flat f) (hn : p ≤ 6*n) (ha : 32*n < 9*p)
include h hf hn ha

omit hf hn in
lemma two_zeros (e2 : f.F x 2 = 0) (e3 : f.F x 3 = 0) : f.ZeroAt x := by
  have hz := h.cutoffZ x (by omega)
  suffices g : f.X x = 0 ∧ f.Y x = 0 from ⟨g.1,g.2,hz⟩
  apply zero23 h.large
  all_goals apply sub_eq_zero.mpr; symm
  all_goals norm_num [Form.F,hz] at e2 e3 ⊢
  all_goals assumption

lemma low_first (ht : 5*n < p) (hx : 0 < x) (hu : x+p ≤ 6*n)
    (hd : (2*p+x)%3=0) : f.ZeroAt x := by
  have hb := one_beta h hf hn ha
  let y := (p+2*x)/3
  let z := (2*p+x)/3
  have hy : y=(p+2*x)/3 := rfl
  have hz : z=(2*p+x)/3 := rfl
  have a := one_above h hf hn ha (x:=y) (by omega) (by omega)
  have b := one_above h hf hn ha (x:=z) (by omega) (by omega)
  have e1 := h.mix hf hb y 1 x 2 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e5 := h.tri hf z 1 x 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  rw [a.eval,sub_zero] at e1
  rw [b.eval,sub_zero,hb] at e5
  have hZ := h.cutoffZ x (by omega)
  suffices g : f.X x = 0 ∧ f.Y x = 0 from ⟨g.1,g.2,hZ⟩
  apply zero25 h.large
  all_goals apply sub_eq_zero.mpr; symm
  all_goals norm_num [Form.F,hZ] at e1 e5 ⊢
  all_goals assumption

lemma low_unit (ht : 5*n < p) (hx : 0 < x) (hu : x+p ≤ 6*n)
    (hd : x%3≠0) : f.ZeroAt x := by
  by_cases hg : (2*p+x)%3=0
  · exact low_first h hf hn ha ht hx hu hg
  have hp := h.third
  have hsum : (p+x)%3=0 := by
    have a : p%3=1 ∨ p%3=2 := by omega
    have b : x%3=1 ∨ x%3=2 := by omega
    rcases a with a|a <;> rcases b with b|b <;> omega
  let y := (p+x)/3
  have hy : y=(p+x)/3 := rfl
  have a := one_above h hf hn ha (x:=y) (by omega) (by omega)
  have b : f.ZeroAt (2*x) := by
    by_cases hg' : 6*n < 2*x+p
    · exact one_above h hf hn ha hg' (by omega)
    exact low_first h hf hn ha ht (by omega) (by omega) (by omega)
  have e2 := h.dbl hf x 2 (2*x) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e4 := h.tri hf y 1 x 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  rw [b.eval,zero_sub,neg_eq_zero] at e2
  rw [a.eval,sub_zero,one_beta h hf hn ha] at e4
  have hz := h.cutoffZ x (by omega)
  suffices g : f.X x = 0 ∧ f.Y x = 0 from ⟨g.1,g.2,hz⟩
  apply zero24 h.large
  all_goals apply sub_eq_zero.mpr; symm
  all_goals norm_num [Form.F,hz] at e2 e4 ⊢
  all_goals assumption

/-- First increase the cutoff on the 3-adic order, then descend in the residue. -/
lemma low_induction (ht : 5*n < p) (k : ℕ) :
    ∀ j, 0 < j → j < p → ¬3^k ∣ j → f.ZeroAt j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro j hj hj' hd
    by_contra he
    obtain ⟨x,hx,hx',⟨hdiv,hne⟩,hmax⟩ := last_bad (p:=p)
      (P:=fun l => (¬3^(k+1) ∣ l) ∧ ¬f.ZeroAt l) hj hj' ⟨hd,he⟩
    apply hne
    by_cases hu : 6*n < x+p
    · exact one_above h hf hn ha hu hx'
    by_cases hv : x%3≠0
    · exact low_unit h hf hn ha ht hx (by omega) hv
    have cop (d : ℕ) : (3^d).Coprime 2 := Nat.Coprime.pow_left d (by decide)
    have b : f.ZeroAt (2*x) := by
      by_contra ne
      have := hmax (2*x) (by omega) (by omega)
        ⟨fun e => hdiv ((cop _).dvd_of_dvd_mul_left e),ne⟩
      omega
    let y := 2*(x/3)
    have hy : y=2*(x/3) := rfl
    have a : f.ZeroAt y := by
      apply ih y (by omega) (by omega)
      intro e
      have hd' := (cop k).dvd_of_dvd_mul_left (show 3^k ∣ 2*(x/3) from e)
      apply hdiv
      rw [pow_succ]
      exact (show x/3*3 = x by omega) ▸ (Nat.mul_dvd_mul_right hd' 3)
    have hb := one_beta h hf hn ha
    have e2 := h.dbl hf x 2 (2*x) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have e3 := h.mix hf hb y 2 x 3 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    rw [b.eval,zero_sub,neg_eq_zero] at e2
    rw [a.eval,sub_zero] at e3
    exact two_zeros h ha e2 e3

lemma low_long (ht : p ≤ 5*n) (hx : 0 < x) (hx' : x < p) : f.ZeroAt x := by
  by_contra he
  obtain ⟨j,hj,hj',hne,hmax⟩ := last_bad (P:=fun j => ¬f.ZeroAt j) hx hx' he
  have above (y : ℕ) (hy : j < y) (hy' : y < p) : f.ZeroAt y :=
    Classical.byContradiction fun ne => (not_le.mpr hy) (hmax y (by omega) hy' ne)
  apply hne
  by_cases hu : 6*n < j+p
  · exact one_above h hf hn ha hu hj'
  have ho := h.odd
  by_cases hw : 2*j < p
  · have z := above (2*j) (by omega) hw
    have e2 := h.dbl hf j 2 (2*j) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have e3 := h.dbl hf j 3 (2*j) 6 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    rw [z.eval,zero_sub,neg_eq_zero] at e2 e3
    exact two_zeros h ha e2 e3
  let s := 2*j-p
  have hs : s=2*j-p := rfl
  have hY := tiny_shift h hf ha (x:=s) (by omega) (by omega) (by omega)
  have hZ := h.cutoffZ s (by omega)
  have e2 := h.dbl hf j 2 s 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e3 := h.dbl hf j 3 s 7 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have z : f.ZeroAt s := by
    have hp := h.third
    by_cases hr : 3*j < 2*p
    · have a := above (3*j-p) (by omega) (by omega)
      have e := h.tri hf j 2 (3*j-p) 7 (by unfold Between;omega) (by unfold Between;omega) (by omega)
      rw [one_beta h hf hn ha,a.eval,zero_sub,neg_eq_zero] at e
      exact h.single (by decide) (by decide) hY hZ ((sub_eq_zero.mp e2).trans e)
    have hgt : 2*p < 3*j := by
      have h3 : p%3=1 ∨ p%3=2 := by omega
      rcases h3 with h3|h3 <;> omega
    have a := above (2*s) (by omega) (by omega)
    have e := h.dbl hf s 2 (2*s) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    exact h.single (by decide) (by decide) hY hZ ((sub_eq_zero.mp e).symm.trans (a.eval 4))
  rw [z.eval,zero_sub,neg_eq_zero] at e2 e3
  exact two_zeros h ha e2 e3

theorem vanish_one : f.Vanish := by
  refine ⟨hf.a,hf.b,hf.c,?_⟩
  intro x hx hx'
  by_cases ht : 5*n < p
  · exact low_induction h hf hn ha ht x x hx hx'
      (Nat.not_dvd_of_pos_of_lt hx (Nat.lt_pow_self (by decide : 1 < 3)))
  exact low_long h hf hn ha (by omega) hx hx'


end
end Moments.Exceptional
