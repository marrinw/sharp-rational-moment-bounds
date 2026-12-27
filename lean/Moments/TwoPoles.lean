module
public import Moments.Common
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {f : Form p} {x y : ℕ}
variable (h : System n p f) (hf : Flat f) (hn : 2*p ≤ 6*n) (ha : 24*n < 9*p)
include h hf hn ha

omit ha in
lemma even_shift (hx : 6*n < x+2*p) (hx' : 2*x<p) (hy : y=2*x) :
    f.Y x = 0 ∧ f.Y y = 0 := by
  have e2 := h.dbl hf x 2 y 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e3 := h.dbl hf x 3 y 6 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e4 := h.dbl hf x 4 y 8 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have hz := h.cutoffZ x hx
  have hz' := h.cutoffZ y (by omega)
  apply even_two h.large (f.X x) (f.Y x) (f.X y) (f.Y y)
  all_goals norm_num [Form.F,hz,hz'] at e2 e3 e4 ⊢
  all_goals assumption

lemma odd_shift (hx : 6*n < 2*x+p) (hx' : x<p) (hy : y=2*x-p) :
    f.Y x = 0 ∧ f.X y = 0 := by
  have e2 := h.dbl hf x 2 y 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e3 := h.dbl hf x 3 y 7 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e4 := h.dbl hf x 4 y 9 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have hz := h.cutoffZ x (by omega)
  have hz' := h.cutoffZ y (by omega)
  apply odd_two h.large (f.X x) (f.Y x) (f.X y) (f.Y y)
  all_goals norm_num [Form.F,hz,hz'] at e2 e3 e4 ⊢
  all_goals assumption

lemma two_high (hx : 6*n+p < 4*x) (hx' : x<p) : f.ZeroAt x := by
  let y := 2*x-p
  have hy : y = 2*x-p := rfl
  have a := odd_shift h hf hn ha (by omega) hx' hy
  have b := (odd_shift h hf hn ha (x:=y) (by omega) (by omega) rfl).1
  have e2 := h.dbl hf x 2 y 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  apply h.single (b:=2) (by decide) (by decide) a.1 (h.cutoffZ x (by omega))
  rw [← sub_eq_zero.mp e2]
  exact Form.ZeroAt.eval ⟨a.2,b,h.cutoffZ y (by omega)⟩ 5

lemma two_beta : f.β = 0 := by
  have hl := h.large
  let x := p-1
  let y := p-3
  have hx : x=p-1 := rfl
  have hy : y=p-3 := rfl
  have e2 := h.tri hf x 2 y 8 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  rw [(two_high h hf hn ha (x:=x) (by omega) (by omega)).eval,
    (two_high h hf hn ha (x:=y) (by omega) (by omega)).eval,sub_zero] at e2
  exact e2.symm

lemma two_middle (hx : p < 2*x) (hm : 2*x+p ≤ 6*n) : f.ZeroAt x := by
  by_contra he
  obtain ⟨j,hj,hj',⟨hl,hr,hne⟩,hmax⟩ := last_bad (p:=p)
    (P:=fun j => p < 2*j ∧ 2*j+p ≤ 6*n ∧ ¬f.ZeroAt j) (x:=x)
    (by omega) (by omega) ⟨hx,hm,he⟩
  let y := 3*j-p
  have hy : y=3*j-p := rfl
  have hY : f.Y y = 0 := by
    by_cases hu : 6*n < 2*y+p
    · exact (odd_shift h hf hn ha hu (by omega) rfl).1
    exact (Classical.byContradiction fun ne => by
      have := hmax y (by omega) (by omega) ⟨by omega,by omega,fun z => ne z.2.1⟩
      omega)
  have hz := h.cutoffZ j (by omega)
  have hz' := h.cutoffZ y (by omega)
  have e2 := h.tri hf j 2 y 7 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e3 := h.tri hf j 3 y 10 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  rw [two_beta h hf hn ha] at e2 e3
  apply hne
  by_cases heven : j%2=0
  · have a := (even_shift h hf hn (x:=j/2) (y:=j) (by omega) (by omega) (by omega)).2
    refine ⟨(wrap_three h.large (f.X j) (f.X y) ?_ ?_).1,a,hz⟩
    all_goals norm_num [Form.F,hz,hz',a,hY] at e2 e3 ⊢
    all_goals assumption
  have ho := h.odd
  have a := (odd_shift h hf hn ha (x:=(p+j)/2) (y:=j) (by omega) (by omega) (by omega)).2
  refine ⟨a,wrap_shift h.large (f.Y j) (f.X y) ?_ ?_,hz⟩
  all_goals norm_num [Form.F,hz,hz',a,hY] at e2 e3 ⊢
  all_goals assumption

lemma two_above (hx : 6*n < x+2*p) (hx' : x < p) : f.ZeroAt x := by
  by_contra he
  obtain ⟨j,hj,hj',⟨hl,hne⟩,hmax⟩ := last_bad (p:=p)
    (P:=fun j => 6*n < j+2*p ∧ ¬f.ZeroAt j) (x:=x)
    (by omega) hx' ⟨hx,he⟩
  have ho := h.odd
  have hz := h.cutoffZ j hl
  apply hne
  by_cases hw : 2*j<p
  · have a := (even_shift h hf hn hl hw rfl).1
    have z : f.ZeroAt (2*j) := by
      by_contra ne
      have := hmax (2*j) (by omega) hw ⟨by omega,ne⟩
      omega
    have e2 := h.dbl hf j 2 (2*j) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    exact h.single (by decide) (by decide) a hz ((sub_eq_zero.mp e2).symm.trans (z.eval 4))
  by_cases hu : 2*j+p ≤ 6*n
  · exact two_middle h hf hn ha (by omega) hu
  let y := 2*j-p
  have hy : y=2*j-p := rfl
  have a := odd_shift h hf hn ha (by omega) hj' hy
  have b : f.Y y = 0 := by
    by_cases hh : 2*y<p
    · exact (even_shift h hf hn (by omega) hh rfl).1
    by_cases hm : 2*y+p ≤ 6*n
    · exact (two_middle h hf hn ha (by omega) hm).2.1
    exact (odd_shift h hf hn ha (x:=y) (by omega) (by omega) rfl).1
  have z : f.ZeroAt y := ⟨a.2,b,h.cutoffZ y (by omega)⟩
  have e2 := h.dbl hf j 2 y 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  exact h.single (by decide) (by decide) a.1 hz ((sub_eq_zero.mp e2).symm.trans (z.eval 5))

theorem vanish_two : f.Vanish := by
  refine ⟨hf.a,hf.b,hf.c,?_⟩
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx hx'
    by_cases ha' : 6*n < x+2*p
    · exact two_above h hf hn ha ha' hx'
    have ho := h.odd
    by_cases hv : x%2=0
    · let y := x/2
      have hy : y=x/2 := rfl
      have z : f.ZeroAt y := ih y (by omega) (by omega) (by omega)
      have e3 := h.dbl hf y 3 x 6 (by unfold Between;omega) (by unfold Between;omega) (by omega)
      have e4 := h.dbl hf y 4 x 8 (by unfold Between;omega) (by unfold Between;omega) (by omega)
      have e5 := h.dbl hf y 5 x 10 (by unfold Between;omega) (by unfold Between;omega) (by omega)
      rw [z.eval,sub_zero] at e3 e4 e5
      apply zero6810 h.large (f.X x) (f.Y x) (f.Z x)
      all_goals apply sub_eq_zero.mpr; symm
      all_goals norm_num [Form.F] at e3 e4 e5 ⊢
      all_goals assumption
    let y := (p+x)/2
    have hy : y=(p+x)/2 := rfl
    have z := two_above h hf hn ha (x:=y) (by omega) (by omega)
    have e2 := h.dbl hf y 2 x 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have e3 := h.dbl hf y 3 x 7 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have e4 := h.dbl hf y 4 x 9 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    rw [z.eval,sub_zero] at e2 e3 e4
    apply zero579 h.large (f.X x) (f.Y x) (f.Z x)
    all_goals apply sub_eq_zero.mpr; symm
    all_goals norm_num [Form.F] at e2 e3 e4 ⊢
    all_goals assumption


end
end Moments.Exceptional
