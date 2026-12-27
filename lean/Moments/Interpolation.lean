module
public import Moments.Denominator

@[expose] public section
open Finset
namespace Moments
noncomputable section

def frac (P : Finset ℕ) (c : ℕ → ℚ) (x : ℚ) := ∑ j ∈ P, c j / ((j:ℚ)-x)

/-- A single partial-fraction step, preserving the free coefficient at infinity. -/
lemma extend_frac {P : Finset ℕ} {a : ℕ} (ha : a ∉ P) (c : ℕ → ℚ) (y b : ℚ) :
    ∃ d : ℕ → ℚ, (∑ j ∈ insert a P, d j) = b + ∑ j ∈ P, c j ∧
      ∀ x : ℚ, (∀ j ∈ insert a P, (j:ℚ) ≠ x) →
        frac (insert a P) d x = (b + (y-x)*frac P c x)/((a:ℚ)-x) ∧
        (∑ j ∈ insert a P, d j / ((j:ℚ)-x)^2) =
          (b + (y-a)*frac P c x)/((a:ℚ)-x)^2 +
          (y-x)/((a:ℚ)-x) * (∑ j ∈ P, c j / ((j:ℚ)-x)^2) := by
  let g := fun j : ℕ => (y-j)/((a:ℚ)-j)*c j
  let d := fun i : ℕ => if i = a then b + ∑ j ∈ P, (c j - g j) else g i
  have hj (j : ℕ) (h : j ∈ P) : (a:ℚ) ≠ j := by
    exact_mod_cast (show a ≠ j by rintro rfl; contradiction)
  have hd (j : ℕ) (h : j ∈ P) : d j = g j := by
    exact ite_eq_right (show j ≠ a by rintro rfl; contradiction)
  have hd0 : d a = b + ∑ j ∈ P, (c j - g j) := by simp [d]
  refine ⟨d,?_,?_⟩
  · rw [sum_insert ha, hd0, sum_congr rfl hd, Finset.sum_sub_distrib]
    ring
  intro x hx
  have ax := sub_ne_zero.mpr (hx a (by simp))
  constructor
  · unfold frac
    rw [sum_insert ha, hd0, sum_congr (s₂:=P) rfl
      (show ∀ j ∈ P, d j / ((j:ℚ)-x) = g j / ((j:ℚ)-x) from fun j h => by rw [hd j h])]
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
  · unfold frac
    rw [sum_insert ha, hd0, sum_congr (s₂:=P) rfl
      (show ∀ j ∈ P, d j / ((j:ℚ)-x)^2 = g j / ((j:ℚ)-x)^2 from fun j h => by rw [hd j h])]
    rw [add_div,add_div b,add_assoc,add_assoc,Finset.sum_div, Finset.mul_sum, Finset.sum_div,
      Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j h
    have aj := sub_ne_zero.mpr (hj j h)
    have jx := sub_ne_zero.mpr (hx j (mem_insert_of_mem h))
    unfold g
    field_simp
    ring

/-- Prescribe the values at distinct nodes and the sum of all residues. -/
theorem interpolate (Y : Finset ℚ) (P : Finset ℕ) (hc : Y.card < P.card)
    (sep : ∀ y ∈ Y, ∀ j ∈ P, (j:ℚ) ≠ y) (f : ℚ → ℚ) (M : ℚ) :
    ∃ c : ℕ → ℚ, (∑ j ∈ P, c j) = M ∧ ∀ y ∈ Y, frac P c y = f y := by
  induction Y using Finset.induction_on generalizing P f M with
  | empty =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by simpa using hc)
    exact ⟨fun i => if i = a then M else 0, by simp [ha], by simp⟩
  | @insert y Y hy ih =>
    obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hc)
    let b := ((a:ℚ)-y)*f y
    let t := fun x : ℚ => (((a:ℚ)-x)*f x - b)/(y-x)
    have card : Y.card < (P.erase a).card := by
      rw [card_insert_of_notMem hy] at hc
      rw [card_erase_of_mem ha]
      omega
    obtain ⟨c,cs,cv⟩ := ih (P.erase a) card
      (fun x hx j hj => sep x (mem_insert_of_mem hx) j (mem_of_mem_erase hj)) t (M-b)
    obtain ⟨d,ds,dv⟩ := extend_frac (notMem_erase a P) c y b
    rw [insert_erase ha] at ds dv
    refine ⟨d,by rw [ds,cs];ring,?_⟩
    intro x hx
    rw [(dv x (sep x hx)).1]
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

/-- One extra pole prescribes the derivative at zero as well. -/
theorem interpolate_jet (Y : Finset ℚ) (P : Finset ℕ) (h0 : 0 ∈ Y)
    (hc : Y.card+1 < P.card) (sep : ∀ y ∈ Y, ∀ j ∈ P, (j:ℚ) ≠ y)
    (f : ℚ → ℚ) (M R : ℚ) :
    ∃ c : ℕ → ℚ, (∑ j ∈ P, c j) = M ∧ (∀ y ∈ Y, frac P c y = f y) ∧
      (∑ j ∈ P, c j / (j:ℚ)^2) = R := by
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hc)
  have a0 := sep 0 h0 a ha
  let b := a*f 0
  let g := fun x : ℚ => if x = 0 then f 0-a*R else (((a:ℚ)-x)*f x - b)/(0-x)
  have card : Y.card < (P.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨c,cs,cv⟩ := interpolate Y (P.erase a) card
    (fun x hx j hj => sep x hx j (mem_of_mem_erase hj)) g (M-b)
  obtain ⟨d,ds,dv⟩ := extend_frac (notMem_erase a P) c 0 b
  rw [insert_erase ha] at ds dv
  refine ⟨d,by rw [ds,cs];ring,?_,?_⟩
  · intro x hx
    rw [(dv x (sep x hx)).1, cv x hx]
    have ax := sub_ne_zero.mpr (sep x hx a ha)
    unfold g
    split
    · subst x
      simp [b,a0]
    · field_simp
      ring
  · have e := (dv 0 (sep 0 h0)).2
    rw [cv 0 h0] at e
    simp only [sub_zero, sub_self, zero_div, zero_mul, add_zero, g, ↓reduceIte] at e
    rw [e]
    unfold b
    field_simp
    ring

/-- The data at half-integral nodes are free. -/
lemma prescribe (m : ℕ) (g : ℕ → ℚ) (free : ℕ → ℚ) :
    ∃ f : ℚ → ℚ, (∀ i ≤ m, f i - f ((i:ℚ)/2)/2 = g i) ∧
      ∀ i : ℕ, f ((i:ℚ)+1/2) = free i := by
  induction m with
  | zero =>
    refine ⟨fun x => if x = 0 then 2*g 0 else free ⌊x⌋₊, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      simp
      ring
    · intro i
      have e : ⌊(i:ℚ)+1/2⌋₊ = i := by
        apply (Nat.floor_eq_iff (by positivity)).mpr
        constructor <;> linarith
      simp only [ite_eq_right (show (i:ℚ)+1/2 ≠ 0 by positivity), e]
  | succ m ih =>
    obtain ⟨f,hf,fr⟩ := ih
    refine ⟨fun x => if x = ((m+1:ℕ):ℚ) then g (m+1)+f (((m+1:ℕ):ℚ)/2)/2 else f x,?_,?_⟩
    · intro i hi
      have hle : (i:ℚ) ≤ ((m+1:ℕ):ℚ) := by exact_mod_cast hi
      have hpos : (0:ℚ) < ((m+1:ℕ):ℚ) := by positivity
      dsimp only
      rw [ite_eq_right (by linarith : (i:ℚ)/2 ≠ ((m+1:ℕ):ℚ))]
      by_cases e : i = m+1
      · subst i; simp
      · rw [ite_eq_right (by exact_mod_cast e : (i:ℚ) ≠ ((m+1:ℕ):ℚ))]
        exact hf i (by omega)
    · intro i
      have he : (i:ℚ)+1/2 ≠ ((m+1:ℕ):ℚ) := by
        intro h
        have : (2*i+1:ℕ) = 2*(m+1) := by
          exact_mod_cast (show 2*(i:ℚ)+1 = 2*((m+1:ℕ):ℚ) by linarith)
        omega
      dsimp only
      rw [ite_eq_right he,fr]

def nodes (m : ℕ) : Finset ℚ :=
  ((range (m+1)).image fun i : ℕ => (i:ℚ)) ∪ ((range ((m+1)/2)).image fun i : ℕ => (i:ℚ)+1/2)

lemma nodes_card (m : ℕ) : (nodes m).card ≤ m+1+(m+1)/2 := by
  unfold nodes
  apply (card_union_le _ _).trans
  simpa only [card_range] using Nat.add_le_add
    (card_image_le (s:=range (m+1)) (f:=fun i : ℕ => (i:ℚ)))
    (card_image_le (s:=range ((m+1)/2)) (f:=fun i : ℕ => (i:ℚ)+1/2))

lemma nodes_int {i m : ℕ} (hi : i ≤ m) : (i:ℚ) ∈ nodes m := by
  unfold nodes
  apply mem_union_left
  exact mem_image.mpr ⟨i, mem_range.mpr (by omega),rfl⟩

lemma nodes_half {i m : ℕ} (hi : i ≤ m) : (i:ℚ)/2 ∈ nodes m := by
  by_cases he : i % 2 = 0
  · have h : (i:ℚ) = 2*((i/2:ℕ):ℚ) := by
      exact_mod_cast (show i = 2*(i/2) by omega)
    rw [show (i:ℚ)/2 = ((i/2:ℕ):ℚ) by linarith]
    exact nodes_int (by omega)
  · have h : (i:ℚ) = 2*((i/2:ℕ):ℚ)+1 := by
      exact_mod_cast (show i = 2*(i/2)+1 by omega)
    unfold nodes
    apply mem_union_right
    refine mem_image.mpr ⟨i/2,mem_range.mpr (by omega),?_⟩
    linarith

lemma nodes_sep {m j : ℕ} (hj : m < j) (y : ℚ) (hy : y ∈ nodes m) : (j:ℚ) ≠ y := by
  unfold nodes at hy
  rcases mem_union.mp hy with hi|hi <;> obtain ⟨i,hii,rfl⟩ := mem_image.mp hi <;>
    rw [mem_range] at hii
  · exact_mod_cast (show j ≠ i by omega)
  · have : (i:ℚ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith

theorem exact_correction {m : ℕ} {P : Finset ℕ} (hp : ∀ j ∈ P, m < j)
    (hc : m+1+(m+1)/2 < P.card) (g free : ℕ → ℚ) (M : ℚ) :
    ∃ c : ℕ → ℚ, (∑ j ∈ P, c j) = M ∧
      (∀ i ≤ m, frac P c i - frac P c ((i:ℚ)/2)/2 = g i) ∧
      ∀ i < (m+1)/2, frac P c ((i:ℚ)+1/2) = free i := by
  obtain ⟨f,hf,ff⟩ := prescribe m g free
  obtain ⟨c,cs,cv⟩ := interpolate (nodes m) P ((nodes_card m).trans_lt hc)
    (fun y hy j hj => nodes_sep (hp j hj) y hy) f M
  refine ⟨c,cs,?_,?_⟩
  · intro i hi
    rw [cv _ (nodes_int hi),cv _ (nodes_half hi),hf i hi]
  · intro i hi
    apply Eq.trans _ (ff i)
    apply cv
    unfold nodes
    apply mem_union_right
    exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

end
end Moments
