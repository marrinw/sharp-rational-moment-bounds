module
public import Moments.Common
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {f : Form p} {x y : ℕ}
variable (h : System n p f) (hf : Flat f) (hn : p ≤ 6*n) (ha : 32*n < 9*p)
include h hf hn ha

lemma one_wrap (hx : 6*n < x+p) (hx' : x < p) (hp : p < 2*x)
    (hu : x+2*p ≤ 16*n) (hy : f.Y (2*x-p) = 0) : f.ZeroAt x := by
  let y := 2*x-p
  have ey : y=2*x-p := rfl
  have e1 := h.dbl hf x 1 y 3 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have e2 := h.dbl hf x 2 y 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have hz := h.cutoffZ x (by omega)
  have hz' := h.cutoffZ y (by omega)
  have hY := h.cutoffY x hx
  change f.Y y = 0 at hy
  refine ⟨(wrap_one h.large (f.X x) (f.X y) ?_ ?_).1,hY,hz⟩
  all_goals norm_num [Form.F,hY,hy,hz,hz'] at e1 e2 ⊢
  all_goals assumption

lemma one_band (hx : 6*n < 2*x) (hx' : x < p) (hu : x+2*p ≤ 16*n) :
    f.ZeroAt x :=
  one_wrap h hf hn ha (by omega) hx' (by omega) hu (h.cutoffY _ (by omega))

lemma one_beta : f.β = 0 := by
  have hl := h.large
  by_cases ht : 16*n < 3*p
  · let x := 3*n+1
    let y := 3*x-p
    have hx : x=3*n+1 := rfl
    have hy : y=3*x-p := rfl
    have e1 := h.tri hf x 1 y 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    rw [(one_band h hf hn ha (x:=x) (by omega) (by omega) (by omega)).eval,
      (one_band h hf hn ha (x:=y) (by omega) (by omega) (by omega)).eval,sub_zero] at e1
    exact e1.symm
  let x := p-1
  let y := p-3
  have hx : x=p-1 := rfl
  have hy : y=p-3 := rfl
  have e1 := h.tri hf x 1 y 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  rw [(one_band h hf hn ha (x:=x) (by omega) (by omega) (by omega)).eval,
    (one_band h hf hn ha (x:=y) (by omega) (by omega) (by omega)).eval,sub_zero] at e1
  exact e1.symm

lemma one_triple (hx : 6*n < x+p) (hl : p < 3*x) (hr : 3*x < 2*p)
    (hz : f.ZeroAt (3*x-p)) : f.ZeroAt x := by
  have e1 := h.tri hf x 1 (3*x-p) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  rw [one_beta h hf hn ha,hz.eval] at e1
  exact h.single (b:=1) (by decide) (by decide) (h.cutoffY x hx)
    (h.cutoffZ x (by omega)) (sub_eq_zero.mp e1).symm

lemma one_double (hx : 6*n < x+p) (hx' : x < p) (hz : f.ZeroAt
    (if 2*x<p then 2*x else 2*x-p)) : f.ZeroAt x := by
  apply h.single (b:=1) (by decide) (by decide) (h.cutoffY x hx) (h.cutoffZ x (by omega))
  have ho := h.odd
  split at hz
  · have e := h.dbl hf x 1 (2*x) 2 (by unfold Between;omega) (by unfold Between;omega) (by omega)
    exact (sub_eq_zero.mp e).symm.trans (hz.eval 2)
  have e := h.dbl hf x 1 (2*x-p) 3 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  exact (sub_eq_zero.mp e).symm.trans (hz.eval 3)

lemma one_short_band (ht : 16*n < 3*p) (hx : p < 2*x) (hu : x+2*p ≤ 16*n) :
    f.ZeroAt x := by
  by_contra he
  obtain ⟨j,hj,hj',⟨hl,hr,hne⟩,hmax⟩ := last_bad (p:=p)
    (P:=fun j => p < 2*j ∧ j+2*p ≤ 16*n ∧ ¬f.ZeroAt j) (x:=x)
    (by omega) (by omega) ⟨hx,hu,he⟩
  by_cases hw : 6*n < 2*j
  · exact hne (one_band h hf hn ha hw hj' hr)
  apply hne
  apply one_triple h hf hn ha (by omega) (by omega) (by omega)
  by_contra ne
  have := hmax (3*j-p) (by omega) (by omega) ⟨by omega,by omega,ne⟩
  omega

/-- In the short range doubling permutes the surviving residues. The predecessor
of the least survivor puts it far enough above one third to use tripling. -/
lemma one_short (ht : 16*n < 3*p) (hx : 6*n < x+p) (hx' : x < p) :
    f.ZeroAt x := by
  classical
  have ho := h.odd
  let S : Set ℕ := {j | 6*n < j+p ∧ j<p ∧ ¬f.ZeroAt j}
  let D (j : ℕ) := if 2*j<p then 2*j else 2*j-p
  have gap (j) (hj : j ∈ S) : 2*j < p ∨ 16*n < j+2*p := by
    obtain ⟨h1,h2,h3⟩ := hj
    by_contra! he
    exact h3 (one_short_band h hf hn ha ht (by omega) he.2)
  have maps : Set.MapsTo D S S := by
    intro j hj
    have g := gap j hj
    obtain ⟨a,b,c⟩ := hj
    refine ⟨?_,?_,fun z => c (one_double h hf hn ha a b z)⟩
    all_goals unfold D; split <;> omega
  have inj : Set.InjOn D S := by
    intro i hi j hj he
    obtain ⟨a,b,_⟩ := hi
    obtain ⟨c,d,_⟩ := hj
    unfold D at he
    split at he <;> split at he <;> omega
  have fin : S.Finite := (range p).finite_toSet.subset fun _ hj => mem_range.mpr hj.2.1
  have sur := ((fin.injOn_iff_bijOn_of_mapsTo maps).mp inj).2.2
  by_contra he
  have ex : ∃ j, j ∈ S := ⟨x,hx,hx',he⟩
  let j := Nat.find ex
  have hj : j ∈ S := Nat.find_spec ex
  obtain ⟨i,hi,eq⟩ := sur hj
  have gi := gap i hi
  have ge : j ≤ i := Nat.find_min' ex hi
  have gd : j ≤ D j := Nat.find_min' ex (maps hj)
  obtain ⟨a,b,c⟩ := hj
  have lo : 2*j < p := by unfold D at gd;split at gd <;> omega
  have lb : 32*n < j+5*p := by unfold D at eq;split at eq <;> omega
  apply c
  apply one_triple h hf hn ha a (by omega) (by omega)
  by_contra ne
  have hle : j ≤ 3*j-p := Nat.find_min' ex (show 3*j-p ∈ S from ⟨by omega,by omega,ne⟩)
  omega


end
end Moments.Exceptional
