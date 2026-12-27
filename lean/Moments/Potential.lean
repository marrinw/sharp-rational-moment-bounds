module
public import Moments.Relations
@[expose] public section
open Finset
namespace Moments.Exceptional
noncomputable section

variable {m p u i x b : ℕ} [Fact p.Prime]

lemma red_unique {r : ℚ} {a b : ZMod p} (ha : Red r a) (hb : Red r b) : a=b := by
  obtain ⟨v,w,hw,hv,h⟩ := ha
  obtain ⟨t,y,hy,ht,g⟩ := hb
  have he : v*y=t*w := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_mul,← hv,← ht];ring
  apply mul_right_cancel₀ (mul_ne_zero hw hy)
  rw [← mul_assoc,h,mul_comm (w:ZMod p),← mul_assoc,g]
  rw [← Int.cast_mul,he,Int.cast_mul]

lemma ordinary {d : ℕ} (hp : p.Prime) (hd : d < b) (hb : b < p) :
    Red ((p:ℚ) / (↑(x+b*p:ℕ)-↑(x+d*p:ℕ))) (1/((b:ZMod p)-(d:ZMod p))) := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (↑(x+b*p:ℕ):ℚ)-↑(x+d*p:ℕ) = p*((b:ℚ)-d) := by push_cast;ring
  rw [he,show (p:ℚ)/(p*((b:ℚ)-d)) = 1/((b:ℚ)-d) by rw [← mul_div_mul_left 1 _ hn,mul_one]]
  exact Red.one.div ((Cycles.nat_red b).sub (Cycles.nat_red d))
    (sub_ne_zero.mpr (Cycles.cast_ne hb (hd.trans hb) hd.ne'))

lemma at_entry (hp : p.Prime) (hl : 3 < p) (hx : 0 < x) (hx' : x < p)
    (hb : b < p) (hi : i < x+b*p) (hi' : i < 3*p) :
    Red (entry p i (x+b*p))
      (if i=0 then 1/(x:ZMod p) else if i=p then 1/(x:ZMod p)^2
      else if i=2*p then 2/(x:ZMod p)^3 else if i=x then 1/(b:ZMod p)
      else if i=x+p then 1/((b:ZMod p)-1)
      else if i=x+2*p then 1/((b:ZMod p)-2) else 0) := by
  have hn : (x:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt hx hx'
  have he : Red (↑(x+b*p:ℕ):ℚ) (x:ZMod p) := by
    simpa using Cycles.nat_red (p:=p) (x+b*p)
  have ht : Red (↑(x+b*p:ℕ)- (p:ℚ)) (x:ZMod p) := by simpa using he.sub Cycles.p_red
  have h2 : Red 2 (2:ZMod p) := by simpa using Cycles.nat_red (p:=p) 2
  unfold entry
  split
  · exact Red.one.div he hn
  split
  · rw [sq];exact Red.one.div (he.mul ht) (mul_ne_zero hn hn)
  split
  · have hh : Red (↑(x+b*p:ℕ)-2*(p:ℚ)) (x:ZMod p) := by
      simpa using he.sub (h2.mul Cycles.p_red)
    rw [pow_succ,sq]
    exact h2.div ((he.mul ht).mul hh) (mul_ne_zero (mul_ne_zero hn hn) hn)
  split
  · subst i
    have h : 0 < b := Nat.pos_of_ne_zero (by intro e;simp [e] at hi)
    simpa using ordinary (x:=x) hp h hb
  split
  · subst i
    have h : 1 < b := by
      by_contra! e
      have := Nat.mul_le_mul_right p e
      omega
    simpa using ordinary (x:=x) hp h hb
  split
  · subst i
    have h : 2 < b := by
      by_contra! e
      have := Nat.mul_le_mul_right p e
      omega
    simpa using ordinary (x:=x) hp h hb
  have hv : (x:ZMod p) ≠ i := by
    intro h
    have hm := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hx',ZMod.val_natCast] at hm
    have hdiv : i/p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hi'
    have hc := Nat.mod_add_div i p
    rw [← hm] at hc
    interval_cases i/p <;> omega
  simpa only [zero_div] using Cycles.p_red.div (he.sub (Cycles.nat_red i)) (sub_ne_zero.mpr hv)

def basisAt (m p : ℕ) (j : ℕ) : Rows m p := fun i => if i.val = j then 1 else 0

lemma vector_eq (hp : p.Prime) (hl : 3 < p) (hu : u < p^2) (hm : m < 3*p)
    (hx : 0 < x) (hx' : x < p) (hv : Good u m p (x+b*p)) :
    vector m p (x+b*p) =
      (1/(x:ZMod p)) • basisAt m p 0 + (1/(x:ZMod p)^2) • basisAt m p p +
      (2/(x:ZMod p)^3) • basisAt m p (2*p) + (1/(b:ZMod p)) • basisAt m p x +
      (1/((b:ZMod p)-1)) • basisAt m p (x+p) +
      (1/((b:ZMod p)-2)) • basisAt m p (x+2*p) := by
  have hb : b < p := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
    have := hv.high
    rw [sq] at hu
    omega
  funext i
  have hi := Nat.le_of_lt_succ i.isLt
  rw [red_unique (vector_red hp hu hv i) (at_entry hp hl hx hx' hb (hi.trans_lt hv.low)
    (hi.trans_lt hm))]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,basisAt]
  split_ifs <;> first | omega | ring

structure Form (p : ℕ) where
  A : ZMod p
  B : ZMod p
  C : ZMod p
  X : ℕ → ZMod p
  Y : ℕ → ZMod p
  Z : ℕ → ZMod p
  α : ZMod p
  β : ZMod p

def Form.U (f : Form p) (x : ℕ) :=
  f.A/(x:ZMod p) + f.B/(x:ZMod p)^2 + f.C/(x:ZMod p)^3

def Form.F (f : Form p) (x b : ℕ) :=
  f.X x/(b:ZMod p) + f.Y x/((b:ZMod p)-1) + f.Z x/((b:ZMod p)-2)

def Form.φ (f : Form p) (x b : ℕ) := f.U x + f.F x b

def Between (n p x b : ℕ) := 0 < x ∧ x < p ∧ 6*n < x+b*p ∧ x+b*p ≤ 32*n

structure System (n p : ℕ) [Fact p.Prime] (f : Form p) : Prop where
  large : 315 < p
  cutoffY : ∀ x, 6*n < x+p → f.Y x = 0
  cutoffZ : ∀ x, 6*n < x+2*p → f.Z x = 0
  cutoffC : 6*n < 2*p → f.C = 0
  twice : ∀ x b y d, Between n p x b → Between n p y d → 2*(x+b*p) = y+d*p →
    f.φ y d - f.φ x b = f.α
  thrice : ∀ x b y d, Between n p x b → Between n p y d → 3*(x+b*p) = y+d*p →
    f.φ y d - f.φ x b = f.β
  mixed : ∀ x b y d, Between n p x b → Between n p y d → 3*(x+b*p) = 2*(y+d*p) →
    f.φ y d - f.φ x b = f.β - f.α

def Form.Vanish (f : Form p) := f.A=0 ∧ f.B=0 ∧ f.C=0 ∧
  ∀ x, 0 < x → x < p → f.X x=0 ∧ f.Y x=0 ∧ f.Z x=0

def formOf (l : Rows m p →ₗ[ZMod p] ZMod p) : Form p where
  A := l (basisAt m p 0)
  B := l (basisAt m p p)
  C := 2*l (basisAt m p (2*p))
  X x := l (basisAt m p x)
  Y x := l (basisAt m p (x+p))
  Z x := l (basisAt m p (x+2*p))
  α := l (vector m p (2*(m+1))) - l (vector m p (m+1))
  β := l (vector m p (3*(m+1))) - l (vector m p (m+1))

variable {n : ℕ}

omit [Fact p.Prime] in
lemma Between.good (h : Between n p x b) : Good (32*n) (6*n) p (x+b*p) :=
  ⟨h.2.2.1,h.2.2.2,fun e => Nat.not_dvd_of_pos_of_lt h.1 h.2.1
    ((Nat.dvd_add_left (dvd_mul_left p b)).mp e)⟩

lemma form_eval (hp : p.Prime) (hl : 315 < p) (hu : 32*n < p^2) (hm : 6*n < 3*p)
    (l : Rows (6*n) p →ₗ[ZMod p] ZMod p) (h : Between n p x b) :
    (formOf l).φ x b = l (vector (6*n) p (x+b*p)) := by
  rw [vector_eq hp (by omega) hu hm h.1 h.2.1 h.good]
  simp only [Form.φ,Form.U,Form.F,formOf,map_add,map_smul,smul_eq_mul]
  ring

lemma basis_high {k : ℕ} (hk : m < k) : basisAt m p k = 0 := by
  funext j
  exact ite_eq_right (by have := j.isLt;omega)

lemma model (hp : p.Prime) (hl : 315 < p) (hu : 32*n < p^2) (hm : 6*n < 3*p)
    (hn : p ≤ 6*n) {l : Rows (6*n) p →ₗ[ZMod p] ZMod p}
    (hl' : ∀ v ∈ columns (32*n) (6*n) p, l v = 0) : System n p (formOf l) := by
  have h := relation hp hu hl'
  have ha : ¬p ∣ 6*n+1 := by
    rintro ⟨k,hk⟩
    have hle : k ≤ 3 := by
      by_contra! e
      have := Nat.mul_le_mul_left p e
      omega
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    interval_cases k <;> omega
  have ha1 : Good (32*n) (6*n) p (6*n+1) := ⟨by omega,by omega,ha⟩
  have ha2 : Good (32*n) (6*n) p (2*(6*n+1)) :=
    ⟨by omega,by omega,hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ha⟩
  have ha3 : Good (32*n) (6*n) p (3*(6*n+1)) :=
    ⟨by omega,by omega,hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) ha⟩
  refine ⟨hl,fun j hj => ?_,fun j hj => ?_,fun hj => ?_,?_,?_,?_⟩
  · simp [formOf,basis_high hj]
  · simp [formOf,basis_high hj]
  · simp [formOf,basis_high hj]
  · intro x b y d h1 h2 he
    rw [form_eval hp hl hu hm l h1,form_eval hp hl hu hm l h2]
    exact h _ _ _ _ h2.good h1.good ha2 ha1 (by rw [← he];ring)
  · intro x b y d h1 h2 he
    rw [form_eval hp hl hu hm l h1,form_eval hp hl hu hm l h2]
    exact h _ _ _ _ h2.good h1.good ha3 ha1 (by rw [← he];ring)
  · intro x b y d h1 h2 he
    rw [form_eval hp hl hu hm l h1,form_eval hp hl hu hm l h2]
    have ee := h _ _ _ _ h2.good h1.good ha3 ha2 (by
      rw [← mul_assoc,mul_comm (y+d*p) 2,← he];ring)
    simp only [formOf]
    rw [sub_sub_sub_cancel_right]
    exact ee


theorem full_of_vanish (hp : p.Prime) (hl : 315 < p) (hu : 32*n < p^2)
    (hm : 6*n < 3*p) (hn : p ≤ 6*n)
    (h : ∀ f : Form p, System n p f → f.Vanish) : Full (32*n) (6*n) p := by
  intro l hl'
  obtain ⟨h0,h1,h2,hx⟩ := h _ (model hp hl hu hm hn hl')
  have h2' : l (basisAt (6*n) p (2*p)) = 0 := by
    have hne : (2:ZMod p) ≠ 0 := by
      simpa using Cycles.cast_ne (p:=p) (by omega : 2 < p) hp.pos (by decide)
    exact (mul_eq_zero.mp h2).resolve_left hne
  have he (j : Fin (6*n+1)) : l (basisAt (6*n) p j.val) = 0 := by
    have := j.isLt
    by_cases hzero : j.val%p = 0
    · have hd := Nat.dvd_of_mod_eq_zero hzero
      obtain ⟨k,hk⟩ := hd
      have hl' : k < 3 := lt_of_mul_lt_mul_left (by omega : p*k < p*3) (Nat.zero_le _)
      rw [hk]
      interval_cases k
      · rw [mul_zero];exact h0
      · rw [mul_one];exact h1
      · rw [mul_comm p 2];exact h2'
    obtain ⟨ha,hb,hc⟩ := hx (j.val%p) (by omega) (Nat.mod_lt _ hp.pos)
    have hd := Nat.mod_add_div j.val p
    have hle : j.val/p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    interval_cases j.val/p
    · rw [show j.val = j.val%p by omega];exact ha
    · rw [show j.val = j.val%p+p by omega];exact hb
    · rw [show j.val = j.val%p+2*p by omega];exact hc
  apply LinearMap.ext
  intro v
  have hv : (∑ j : Fin (6*n+1), v j • basisAt (6*n) p j.val) = v := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,basisAt,Fin.val_inj,mul_ite]
  rw [← hv,map_sum]
  exact sum_eq_zero fun j _ => by rw [map_smul,he,smul_zero]


end
end Moments.Exceptional
