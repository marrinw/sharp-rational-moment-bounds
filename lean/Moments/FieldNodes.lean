module
public import Moments.Paths
@[expose] public section
open Finset
namespace Moments.Cycles
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def frac (P : Finset ℕ) (c : ℕ → ZMod p) (x : ZMod p) := ∑ j ∈ P, c j / ((j:ZMod p)-x)

/-- A single partial-fraction step, preserving the free coefficient at infinity. -/
lemma extend_frac {P : Finset ℕ} {a : ℕ} (ha : a ∉ P) (hp : ∀ i ∈ insert a P, i < p) (c : ℕ → ZMod p) (y b : ZMod p) :
    ∃ d : ℕ → ZMod p, (∑ j ∈ insert a P, d j) = b + ∑ j ∈ P, c j ∧
      ∀ x : ZMod p, (∀ j ∈ insert a P, (j:ZMod p) ≠ x) →
        frac (insert a P) d x = (b + (y-x)*frac P c x)/((a:ZMod p)-x) := by
  let g := fun j : ℕ => (y-j)/((a:ZMod p)-j)*c j
  let d := fun i : ℕ => if i = a then b + ∑ j ∈ P, (c j - g j) else g i
  have hj (j : ℕ) (h : j ∈ P) : (a:ZMod p) ≠ j := by
    intro e
    have he := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (hp _ (by simp)),ZMod.val_natCast_of_lt (hp _ (mem_insert_of_mem h))] at he
    exact ha (he.symm ▸ h)
  have hd (j : ℕ) (h : j ∈ P) : d j = g j := by
    exact ite_eq_right (show j ≠ a by rintro rfl; contradiction)
  have hd0 : d a = b + ∑ j ∈ P, (c j - g j) := by simp [d]
  refine ⟨d,?_,?_⟩
  · rw [sum_insert ha, hd0, sum_congr rfl hd, Finset.sum_sub_distrib]
    ring
  intro x hx
  have ax := sub_ne_zero.mpr (hx a (by simp))
  unfold frac
  rw [sum_insert ha, hd0, sum_congr (s₂:=P) rfl
    (show ∀ j ∈ P, d j / ((j:ZMod p)-x) = g j / ((j:ZMod p)-x) from fun j h => by rw [hd j h])]
  rw [add_div, add_div b, add_assoc, Finset.sum_div, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j h
  have aj := sub_ne_zero.mpr (hj j h)
  have jx := sub_ne_zero.mpr (hx j (mem_insert_of_mem h))
  unfold g
  field_simp
  ring
/-- Prescribe the values at distinct nodes and the sum of all residues. -/
theorem interpolate (Y : Finset (ZMod p)) (P : Finset ℕ) (hc : Y.card < P.card)
    (sep : ∀ y ∈ Y, ∀ j ∈ P, (j:ZMod p) ≠ y) (f : ZMod p → ZMod p) (M : ZMod p) (hp : ∀ j ∈ P, j < p) :
    ∃ c : ℕ → ZMod p, (∑ j ∈ P, c j) = M ∧ ∀ y ∈ Y, frac P c y = f y := by
  induction Y using Finset.induction_on generalizing P f M with
  | empty =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by simpa using hc)
    exact ⟨fun i => if i = a then M else 0, by simp [ha], by simp⟩
  | @insert y Y hy ih =>
    obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hc)
    let b := ((a:ZMod p)-y)*f y
    let t := fun x : ZMod p => (((a:ZMod p)-x)*f x - b)/(y-x)
    have card : Y.card < (P.erase a).card := by
      rw [card_insert_of_notMem hy] at hc
      rw [card_erase_of_mem ha]
      omega
    obtain ⟨c,cs,cv⟩ := ih (P.erase a) card
      (fun x hx j hj => sep x (mem_insert_of_mem hx) j (mem_of_mem_erase hj)) t (M-b) (fun _ h => hp _ (mem_of_mem_erase h))
    obtain ⟨d,ds,dv⟩ := extend_frac (notMem_erase a P) (by rw [insert_erase ha];exact hp) c y b
    rw [insert_erase ha] at ds dv
    refine ⟨d,by rw [ds,cs];ring,?_⟩
    intro x hx
    rw [dv x (sep x hx)]
    have ax := sub_ne_zero.mpr (sep x hx a ha)
    rcases mem_insert.mp hx with rfl | h
    · unfold b
      field_simp
      ring
    · have yx := sub_ne_zero.mpr (show y ≠ x by rintro rfl; contradiction)
      rw [cv x h]
      unfold t
      field_simp
      ring


def safe (m p : ℕ) := Icc ((p+m)/2+1) (p-1)
def shortNodes (m p : ℕ) := insert 0 (Icc (p/2+1) m)

lemma cast_ne {a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    (a:ZMod p) ≠ b := by
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at e
  contradiction

lemma safe_interp {n : ℕ} (_hn : 3 ≤ n) (hm : 6*n < p) (hu : 3*p ≤ 32*n)
    (a : ℕ → ZMod p) (ha : a 0 = 0) :
    ∃ c : ℕ → ZMod p, (∑ j ∈ safe (6*n) p, c j) = 0 ∧
      frac (safe (6*n) p) c 0 = 0 ∧
      (10*n < p → ∀ j ∈ shortNodes (6*n) p, frac (safe (6*n) p) c j = a j) ∧
      (p ≤ 10*n → ∀ j : ℕ, frac (safe (6*n) p) c j = 0) := by
  by_cases hl : 10*n < p
  · let Y := (shortNodes (6*n) p).image (fun j : ℕ => (j:ZMod p))
    have hc : Y.card < (safe (6*n) p).card := by
      apply card_image_le.trans_lt
      unfold shortNodes safe
      rw [card_insert_of_notMem (by simp),Nat.card_Icc,Nat.card_Icc]
      omega
    have hy (j : ℕ) (hj : j ∈ shortNodes (6*n) p) : j ≤ 6*n := by
      rcases mem_insert.mp hj with h|h
      · omega
      exact (mem_Icc.mp h).2
    have hsep : ∀ y ∈ Y, ∀ t ∈ safe (6*n) p, (t:ZMod p) ≠ y := by
      intro y h t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := hy j hj
      have := mem_Icc.mp ht
      exact cast_ne (by omega) (by omega) (by omega)
    obtain ⟨c,hs,hf⟩ := interpolate Y (safe (6*n) p) hc hsep (fun z => a z.val) 0
      (fun t ht => by have := mem_Icc.mp ht;omega)
    have he (j : ℕ) (hj : j ∈ shortNodes (6*n) p) :
        frac (safe (6*n) p) c j = a j := by
      rw [hf _ (mem_image_of_mem _ hj), ZMod.val_natCast_of_lt ((hy j hj).trans_lt hm)]
    exact ⟨c,hs,by simpa [ha] using he 0 (mem_insert_self ..),fun _ => he,fun h => (hl.not_ge h).elim⟩
  exact ⟨fun _ => 0,by simp,by simp [frac],fun h => (hl h).elim,by simp [frac]⟩


def tailNodes (m p : ℕ) := Icc 1 ((m+p)/2)

def pole (m p j : ℕ) := if j ≤ m then p+j else j

def ratio (n p i : ℕ) [Fact p.Prime] : ZMod p :=
  if i%2 = 0 ∨ 10*n < p then 1/2 else 1/3

def rate (m p i : ℕ) [Fact p.Prime] : ZMod p :=
  if half p i ≤ m then (if i%2=0 then 1/2 else 1/3) else 1

/-- A residue outside the pole window is a paired node. The smooth part
    interpolates precisely these values so no pole at that residue is needed. -/
theorem split_data {n : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hm : 6*n < p)
    (hu : 3*p ≤ 32*n) (g : ℕ → ZMod p) (hg : ∀ i ∈ trapped (6*n) p, g i = 0) :
    ∃ c d : ℕ → ZMod p, (∑ j ∈ safe (6*n) p, c j) = 0 ∧
      (∀ j ∈ tailNodes (6*n) p, 16*n < pole (6*n) p j → d j = 0) ∧
      ∀ i ≤ 6*n, (frac (safe (6*n) p) c i - frac (safe (6*n) p) c (half p i)/2) +
        (if i = 0 then 0 else d i - rate (6*n) p i * d (half p i)) = if i = 0 then 0 else g i := by
  obtain ⟨a,ha,he⟩ := solve_paths hp (by omega) hm g (fun i => ratio n p i)
    hg
  obtain ⟨c,hc,hz,hpair,hsmall⟩ := safe_interp hn hm hu a (ha 0 (by simp))
  let F := fun j : ℕ => frac (safe (6*n) p) c j
  let d := fun j : ℕ => if j ≤ 6*n then a j - F j else -(F j/2)
  refine ⟨c,d,hc,?_,?_⟩
  · intro j hj' hj
    have := mem_Icc.mp hj'
    unfold pole at hj
    split at hj
    · rename_i hl
      have h : j ∈ shortNodes (6*n) p := mem_insert_of_mem (mem_Icc.mpr ⟨by omega,hl⟩)
      unfold d F
      rw [ite_eq_left hl,hpair (by omega) _ h,sub_self]
    omega
  intro i hi
  by_cases h0 : i = 0
  · subst i
    simp [half,hz]
  have hh := half_spec hp (by omega) (by omega : 0 < i) (hi.trans_lt hm)
  have hi' : i ∈ Icc 1 (6*n) := mem_Icc.mpr ⟨by omega,hi⟩
  rw [ite_eq_right h0,ite_eq_right h0,← he i hi']
  change (F i - F (half p i)/2) + (d i - rate _ _ _ * d (half p i)) = _
  unfold d rate ratio
  rw [ite_eq_left hi]
  by_cases hl : half p i ≤ 6*n
  · rw [ite_eq_left hl,ite_eq_left hl]
    by_cases heven : i%2 = 0
    · rw [ite_eq_left heven,ite_eq_left (Or.inl heven)]
      ring
    rw [ite_eq_right heven]
    by_cases ht : 10*n < p
    · have hh' : half p i ∈ shortNodes (6*n) p := by
        apply mem_insert_of_mem
        have hht := hh.2.2.1
        rw [turn,ite_eq_right heven] at hht
        exact mem_Icc.mpr ⟨by omega,hl⟩
      rw [ite_eq_left (Or.inr ht),show F (half p i) = a (half p i) from hpair ht _ hh']
      ring
    rw [ite_eq_right (by tauto : ¬(i%2=0 ∨ 10*n < p))]
    have hf : F (half p i) = 0 := hsmall (by omega) _
    rw [hf]
    ring
  rw [ite_eq_right hl,ite_eq_right hl,ha (half p i) (fun e => hl (mem_Icc.mp e).2)]
  ring


end
end Moments.Cycles
