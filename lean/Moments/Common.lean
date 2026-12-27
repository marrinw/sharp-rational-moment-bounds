module
public import Moments.SmallField
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {f : Form p} {x y : ℕ}

def Form.delta (f : Form p) (x y : ℕ) := f.α - f.U y + f.U x

lemma System.d (h : System n p f) (x b y d : ℕ) (h1 : Between n p x b)
    (h2 : Between n p y d) (he : 2*(x+b*p) = y+d*p) :
    f.F y d - f.F x b = f.delta x y := by
  have e := h.twice x b y d h1 h2 he
  simp only [Form.φ] at e
  rw [Form.delta,← e]
  ring

lemma System.delta_low (h : System n p f) (ha : 30*n ≤ 7*p)
    (hx : 2*p < 5*x) (hx' : 2*x < p) (hn : p ≤ 6*n) :
    f.delta x (2*x) = 0 := by
  have h1 := h.d x 1 (2*x) 2 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have h2 := h.d x 2 (2*x) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have hY := h.cutoffY x (by omega)
  have hY' := h.cutoffY (2*x) (by omega)
  have hZ := h.cutoffZ x (by omega)
  have hZ' := h.cutoffZ (2*x) (by omega)
  apply const_low h.large (f.X x) (f.X (2*x))
  · simpa [Form.F,hY,hY',hZ,hZ'] using h1
  · simpa [Form.F,hY,hY',hZ,hZ'] using h2

lemma System.delta_high (h : System n p f) (ha : 7*p < 30*n)
    (hx : 6*n < 2*x) (hx' : x < p) (hx'' : x+3*p ≤ 16*n) :
    f.delta x (2*x-p) = 0 := by
  let y := 2*x-p
  have ey : y = 2*x-p := rfl
  have h1 := h.d x 1 y 3 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have h2 := h.d x 2 y 5 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have h3 := h.d x 3 y 7 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have hY := h.cutoffY x (by omega)
  have hY' := h.cutoffY y (by omega)
  have hZ := h.cutoffZ x (by omega)
  have hZ' := h.cutoffZ y (by omega)
  apply const_high h.large (f.X x) (f.X y)
  · simpa [Form.F,hY,hY',hZ,hZ'] using h1
  · simpa [Form.F,hY,hY',hZ,hZ'] using h2
  · simpa [Form.F,hY,hY',hZ,hZ'] using h3

lemma System.delta_two (h : System n p f) (ha : 24*n < 9*p)
    (hx : p < 4*x) (hx' : 3*x < p) (hn : 2*p ≤ 6*n) :
    f.delta x (2*x) = 0 := by
  have h1 := h.d x 2 (2*x) 4 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have h2 := h.d x 3 (2*x) 6 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have h3 := h.d x 4 (2*x) 8 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have h4 := h.d x 5 (2*x) 10 (by unfold Between;omega) (by unfold Between;omega) (by omega)
  have hZ := h.cutoffZ x (by omega)
  have hZ' := h.cutoffZ (2*x) (by omega)
  apply const_two h.large (f.X x) (f.Y x) (f.X (2*x)) (f.Y (2*x))
  all_goals norm_num [Form.F,hZ,hZ'] at h1 h2 h3 h4 ⊢
  all_goals assumption

def Form.poly (f : Form p) (t : ZMod p) :=
  8*f.α*t^3 + 4*f.A*t^2 + 6*f.B*t + 7*f.C

lemma System.root (h : System n p f) (hx : 0 < x) (hx' : x < p)
    (hy : (y:ZMod p) = 2*(x:ZMod p)) (hz : f.delta x y = 0) : f.poly x = 0 := by
  have nx : (x:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt hx hx'
  have n2 : (2:ZMod p) ≠ 0 := num_ne h.large 2 (by decide) (by decide)
  unfold Form.delta Form.U at hz
  rw [hy] at hz
  unfold Form.poly
  linear_combination (norm := (field_simp; ring)) 8 * (x:ZMod p)^3 * hz

structure Flat (f : Form p) : Prop where
  alpha : f.α = 0
  a : f.A = 0
  b : f.B = 0
  c : f.C = 0

lemma Flat.u (h : Flat f) (x : ℕ) : f.U x = 0 := by
  simp [Form.U,h.a,h.b,h.c]

lemma cubic (hl : 315 < p) (x : ℕ)
    (h : ∀ j : ℕ, x ≤ j → j ≤ x+3 → f.poly j = 0) : Flat f := by
  have e0 := h x le_rfl (by omega)
  have e1 := h (x+1) (by omega) (by omega)
  have e2 := h (x+2) (by omega) (by omega)
  have e3 := h (x+3) (by omega) (by omega)
  unfold Form.poly at e0 e1 e2 e3
  push_cast at e1 e2 e3
  have hα : f.α = 0 := by
    apply (mul_eq_zero.mp (show (48:ZMod p)*f.α=0 from ?_)).resolve_left
      (num_ne hl 48 (by decide) (by decide))
    linear_combination e3 - 3*e2 + 3*e1 - e0
  rw [hα] at e0 e1 e2
  have ha : f.A = 0 := by
    apply (mul_eq_zero.mp (show (8:ZMod p)*f.A=0 from ?_)).resolve_left
      (num_ne hl 8 (by decide) (by decide))
    linear_combination e2 - 2*e1 + e0
  rw [ha] at e0 e1
  have hb : f.B = 0 := by
    apply (mul_eq_zero.mp (show (6:ZMod p)*f.B=0 from ?_)).resolve_left
      (num_ne hl 6 (by decide) (by decide))
    linear_combination e1 - e0
  rw [hb] at e0
  refine ⟨hα,ha,hb,?_⟩
  apply (mul_eq_zero.mp (show (7:ZMod p)*f.C=0 from ?_)).resolve_left
    (num_ne hl 7 (by decide) (by decide))
  linear_combination e0

theorem System.flat (h : System n p f) (hn : p ≤ 6*n)
    (hr : 32*n < 9*p ∨ 2*p ≤ 6*n ∧ 24*n < 9*p) : Flat f := by
  have hl := h.large
  by_cases ht : 2*p ≤ 6*n
  · have ha : 24*n < 9*p := by omega
    apply cubic hl (p/4+1)
    intro j hj hj'
    exact h.root (by omega) (by omega) (by push_cast;rfl : (↑(2*j:ℕ):ZMod p)=_)
      (h.delta_two ha (by omega) (by omega) ht)
  by_cases ha : 30*n ≤ 7*p
  · apply cubic hl (2*p/5+1)
    intro j hj hj'
    exact h.root (by omega) (by omega) (by push_cast;rfl : (↑(2*j:ℕ):ZMod p)=_)
      (h.delta_low ha (by omega) (by omega) hn)
  apply cubic hl (3*n+1)
  intro j hj hj'
  have eq : (↑(2*j-p:ℕ):ZMod p) = 2*(j:ZMod p) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero];push_cast;rfl
  exact h.root (by omega) (by omega) eq (h.delta_high (by omega) (by omega) (by omega) (by omega))


lemma System.dbl (h : System n p f) (hf : Flat f) (x b y d : ℕ) (h1 : Between n p x b)
    (h2 : Between n p y d) (he : 2*(x+b*p) = y+d*p) :
    f.F y d - f.F x b = 0 := by
  simpa only [Form.φ,hf.u,zero_add,hf.alpha] using h.twice x b y d h1 h2 he

lemma System.tri (h : System n p f) (hf : Flat f) (x b y d : ℕ) (h1 : Between n p x b)
    (h2 : Between n p y d) (he : 3*(x+b*p) = y+d*p) :
    f.F y d - f.F x b = f.β := by
  simpa only [Form.φ,hf.u,zero_add] using h.thrice x b y d h1 h2 he

lemma System.mix (h : System n p f) (hf : Flat f) (hb : f.β = 0) (x b y d : ℕ)
    (h1 : Between n p x b) (h2 : Between n p y d) (he : 3*(x+b*p) = 2*(y+d*p)) :
    f.F y d - f.F x b = 0 := by
  simpa only [Form.φ,hf.u,zero_add,hf.alpha,hb,sub_zero] using h.mixed x b y d h1 h2 he

def Form.ZeroAt (f : Form p) (x : ℕ) := f.X x=0 ∧ f.Y x=0 ∧ f.Z x=0

lemma Form.ZeroAt.eval (h : f.ZeroAt x) (b : ℕ) : f.F x b = 0 := by
  simp [Form.F,h.1,h.2.1,h.2.2]

lemma System.odd (h : System n p f) : p % 2 = 1 := by
  have hl := h.large
  exact (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)

lemma System.third (h : System n p f) : p % 3 ≠ 0 := by
  have hl := h.large
  exact fun e => (by omega : 3 ≠ p)
    ((Nat.prime_dvd_prime_iff_eq (by decide) (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero e))

omit [Fact p.Prime] in
lemma last_bad {P : ℕ → Prop} (hx : 0 < x) (hx' : x < p) (hp : P x) :
    ∃ j, 0 < j ∧ j < p ∧ P j ∧ ∀ y, 0 < y → y < p → P y → y ≤ j := by
  classical
  let s := (range p).filter fun j => 0 < j ∧ P j
  have hm (j : ℕ) : j ∈ s ↔ j < p ∧ 0 < j ∧ P j := by simp [s]
  have hn : s.Nonempty := ⟨x,(hm x).mpr ⟨hx',hx,hp⟩⟩
  have ⟨a,b,c⟩ := (hm _).mp (s.max'_mem hn)
  exact ⟨_,b,a,c,fun y hy hy' e => le_max' _ _ ((hm y).mpr ⟨hy',hy,e⟩)⟩


lemma System.single (h : System n p f) {b : ℕ} (hb : 0 < b) (hb' : b ≤ 315)
    (hy : f.Y x = 0) (hz : f.Z x = 0) (e : f.F x b = 0) : f.ZeroAt x := by
  have nb : (b:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hb (hb'.trans_lt h.large)
  simp [Form.F,hy,hz,div_eq_zero_iff,nb] at e
  exact ⟨e,hy,hz⟩


end
end Moments.Exceptional
