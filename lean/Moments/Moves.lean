module
public import Moments.PoleEffects
@[expose] public section
open Finset
namespace Moments.Cycles
noncomputable section

def move (t : ℕ) : Vec := Grid.swaps t 0 (fun _ => 1)
def changeAt (a t : ℕ) : Vec := fun v => move t v - move a v

structure Valid (u m p t : ℕ) : Prop where
  low : m < t
  high : 2*t ≤ u
  unit : ¬p ∣ t

structure Change (u m p : ℕ) (H : ℤ) (w : Vec) : Prop where
  support : ∀ v ≤ m, w v = 0
  away : ∀ v, p ∣ v → w v = 0
  mass : Q u w = 0
  logs : ∀ r, L u r w = 0
  bound : height u w ≤ H

variable {u m p t a : ℕ}

lemma Valid.move_eq (h : Valid u m p t) (i : ℕ) : S u i (move t) = -effect t i := by
  have he := Grid.swaps_apply (j:=t) (r:=0) (u:=u) (by have := h.low;omega)
    (by simpa using h.high) (fun _ => 1) (fun v => ((v:ℚ)-i)⁻¹)
  simpa [move,S,effect,div_eq_mul_inv] using he

lemma Valid.move_bound (h : Valid u m p t) : height u (move t) ≤ 2 := by
  simpa [move] using Grid.swaps_height (j:=t) (r:=0) (u:=u) (c:=fun _ => 1) (M:=1)
    (by have := h.low;omega) (by simpa using h.high) (by simp)

lemma Valid.move_away (h : Valid u m p t) (hp : p.Prime) (h2 : 2 < p)
    {v : ℕ} (hv : p ∣ v) : move t v = 0 := by
  have h1 : t ≠ v := by rintro rfl;exact h.unit hv
  have h3 : 2*t ≠ v := by
    rintro rfl
    exact hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) h2) h.unit hv
  simp only [move,Grid.swaps,zero_add,sum_range_one,Nat.add_zero,ite_eq_right h1,ite_eq_right h3,sub_zero]

lemma change_valid (hp : p.Prime) (h2 : 2 < p) (ha : Valid u m p a) (ht : Valid u m p t) :
    Change u m p 4 (changeAt a t) := by
  have ht0 := (Nat.zero_le _).trans_lt ht.low
  have ha0 := (Nat.zero_le _).trans_lt ha.low
  have ht' : 2*(t+0) ≤ u := ht.high
  have ha' : 2*(a+0) ≤ u := ha.high
  constructor
  · intro v hv
    unfold changeAt move
    rw [Grid.swaps_support ht.low hv,Grid.swaps_support ha.low hv,sub_zero]
  · intro v hv
    rw [changeAt,ht.move_away hp h2 hv,ha.move_away hp h2 hv,sub_zero]
  · have hq : Q u (changeAt a t) = Q u (move t) - Q u (move a) := by
      simp [Q,changeAt,sum_sub_distrib]
    rw [hq,move,move,Grid.swaps_mass ht0 ht',Grid.swaps_mass ha0 ha',sub_zero]
  · intro r
    have he : L u r (changeAt a t) = L u r (move t) - L u r (move a) := by
      simp [L,changeAt,sub_mul,sum_sub_distrib]
    rw [he,move,move,Grid.swaps_log ht0 ht',Grid.swaps_log ha0 ha',sub_self]
  · unfold height changeAt
    apply (sum_le_sum fun _ _ => abs_sub _ _).trans
    rw [sum_add_distrib]
    exact (add_le_add ht.move_bound ha.move_bound).trans (by decide)

lemma move_sum {s : Finset ℕ} {T : ℕ → ℕ} {z : ℕ → ℤ} {H : ℤ}
    (hp : p.Prime) (h2 : 2 < p) (ha : Valid u m p a)
    (ht : ∀ j ∈ s, z j ≠ 0 → Valid u m p (T j))
    (hz : ∀ j ∈ s, |z j| ≤ H) (hH : 0 ≤ H) :
    ∃ w, Change u m p (s.card*(4*H)) w ∧
      ∀ i, S u i w = ∑ j ∈ s, (z j:ℚ)*(effect a i - effect (T j) i) := by
  let b := fun j => if z j = 0 then (0 : Vec) else changeAt a (T j)
  have hb (j : ℕ) (hj : j ∈ s) : Change u m p 4 (b j) := by
    unfold b
    split
    · constructor <;> simp [Q,L,height]
    · rename_i he
      exact change_valid hp h2 ha (ht j hj he)
  refine ⟨mix s z b,⟨?_,?_,?_,?_,mix_height (fun j hj => (hb j hj).bound) hz hH⟩,?_⟩
  · intro v hv
    exact sum_eq_zero fun j hj => by rw [(hb j hj).support _ hv,zero_mul]
  · intro v hv
    exact sum_eq_zero fun j hj => by rw [(hb j hj).away _ hv,zero_mul]
  · rw [Q_mix]
    exact sum_eq_zero fun j hj => by rw [(hb j hj).mass,zero_mul]
  · intro r
    rw [mix_logs]
    exact sum_eq_zero fun j hj => by rw [(hb j hj).logs,zero_mul]
  intro i
  rw [mix_moments]
  apply sum_congr rfl
  intro j hj
  by_cases e : z j = 0
  · simp [e]
  have he : S u i (b j) = S u i (move (T j)) - S u i (move a) := by
    simp [b,e,changeAt,S,sub_div,sum_sub_distrib]
  rw [he,(ht j hj e).move_eq,ha.move_eq]
  ring

lemma Change.add {H K : ℤ} {x y : Vec} (h : Change u m p H x) (g : Change u m p K y) :
    Change u m p (H+K) (fun v => x v + y v) := by
  constructor
  · intro v hv
    rw [h.support _ hv,g.support _ hv,add_zero]
  · intro v hv
    rw [h.away _ hv,g.away _ hv,add_zero]
  · simpa only [Q,sum_add_distrib,add_zero] using congrArg₂ (·+·) h.mass g.mass
  · intro r
    simpa only [L,Int.cast_add,add_mul,sum_add_distrib,add_zero] using congrArg₂ (·+·) (h.logs r) (g.logs r)
  · unfold height
    apply (sum_le_sum fun _ _ => abs_add_le _ _).trans
    rw [sum_add_distrib]
    exact add_le_add h.bound g.bound

end
end Moments.Cycles
