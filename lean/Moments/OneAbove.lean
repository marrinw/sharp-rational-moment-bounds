module
public import Moments.OnePole
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {f : Form p} {x y : ℕ}
variable (h : System n p f) (hf : Flat f) (hn : p ≤ 6*n) (ha : 32*n < 9*p)
include h hf hn ha

omit hn in
lemma tiny_shift (hx : 0 < x) (hx' : 2*x < p) (hu : x+4*p ≤ 16*n) :
    f.Y x = 0 := by
  let y := 2*x
  have hy : y=2*x := rfl
  have e2 := h.dbl hf x 2 y 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e3 := h.dbl hf x 3 y 6 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e4 := h.dbl hf x 4 y 8 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have hz := h.cutoffZ x (by omega)
  have hz' := h.cutoffZ y (by omega)
  refine (even_two h.large (f.X x) (f.Y x) (f.X y) (f.Y y) ?_ ?_ ?_).1
  all_goals norm_num [Form.F,hz,hz'] at e2 e3 e4 ⊢
  all_goals assumption

lemma shift_pole (hx : 6*n < x+p) (hx' : x<p) (hl : 2*p ≤ 3*x)
    (hu : 2*x ≤ 6*n) : f.Y (2*x-p) = 0 := by
  let s := 2*x-p
  have hs : s=2*x-p := rfl
  have hz := h.cutoffZ s (by omega)
  have ho := h.odd
  by_cases hw : 2*s<p
  · let y := 2*s
    have hy : y=2*s := rfl
    have e2 := h.dbl hf s 2 y 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have e3 := h.dbl hf s 3 y 6 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have hY := h.cutoffY y (by omega)
    have hz' := h.cutoffZ y (by omega)
    apply even_one h.large (f.X s) (f.Y s) (f.X y)
    all_goals norm_num [Form.F,hz,hz',hY] at e2 e3 ⊢
    all_goals assumption
  have hX : f.X s = 0 := by
    have e1 := h.dbl hf x 1 s 3 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have e2 := h.dbl hf x 2 s 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    have hY := h.cutoffY x hx
    have hz' := h.cutoffZ x (by omega)
    apply wrap_pair h.large (f.X x) (f.X s) (f.Y s)
    all_goals norm_num [Form.F,hz,hz',hY] at e1 e2 ⊢
    all_goals assumption
  let y := 2*s-p
  have hy : y=2*s-p := rfl
  have hY := tiny_shift h hf ha (x:=y) (by omega) (by omega) (by omega)
  have hz' := h.cutoffZ y (by omega)
  have e2 := h.dbl hf s 2 y 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e3 := h.dbl hf s 3 y 7 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  apply kill_one h.large (f.Y s) (f.X y)
  all_goals norm_num [Form.F,hz,hz',hY,hX] at e2 e3 ⊢
  all_goals assumption

theorem one_above (hx : 6*n < x+p) (hx' : x < p) : f.ZeroAt x := by
  by_cases ht : 16*n < 3*p
  · exact one_short h hf hn ha ht hx hx'
  by_contra he
  obtain ⟨j,hj,hj',⟨hl,hne⟩,hmax⟩ := last_bad (p:=p)
    (P:=fun j => 6*n < j+p ∧ ¬f.ZeroAt j) (x:=x) (by omega) hx' ⟨hx,he⟩
  have ho := h.odd
  apply hne
  by_cases hw : 2*j < p
  · apply one_double h hf hn ha hl hj'
    simp only [hw,↓reduceIte]
    by_contra ne
    have := hmax (2*j) (by omega) hw ⟨by omega,ne⟩
    omega
  by_cases hu : 6*n < 2*j
  · exact one_band h hf hn ha hu hj' (by omega)
  by_cases hr : 2*p ≤ 3*j
  · exact one_wrap h hf hn ha hl hj' (by omega) (by omega)
      (shift_pole h hf hn ha hl hj' hr (by omega))
  apply one_triple h hf hn ha hl (by omega) (by omega)
  by_contra ne
  have := hmax (3*j-p) (by omega) (by omega) ⟨by omega,ne⟩
  omega

end
end Moments.Exceptional
