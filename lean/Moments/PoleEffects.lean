module
public import Moments.FieldNodes
@[expose] public section
open Finset
namespace Moments.Cycles
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma nat_red (a : ℕ) : Red (a:ℚ) (a:ZMod p) := by simpa using Red.int (p:=p) a
lemma p_red : Red (p:ℚ) (0:ZMod p) := by simpa using nat_red (p:=p) p

lemma index_half {i : ℕ} (hp : p.Prime) (h2 : 2 < p) (hi : i < p) :
    half p i < p ∧ 2*half p i = i + turn p i ∧ (2:ZMod p)*↑(half p i) = ↑i := by
  by_cases h : i = 0
  · simp [h,half,turn,hp.pos]
  have hh := half_spec hp h2 (by omega : 0 < i) hi
  refine ⟨hh.2.1,hh.2.2.1,?_⟩
  have he : (↑(2*half p i:ℕ):ZMod p) = ↑i := by
    rw [hh.2.2.1,Nat.cast_add,turn]
    split <;> simp
  simpa using he

def effect (t i : ℕ) : ℚ := 1/((t:ℚ)-i) - 1/(↑(2*t:ℕ)-(i:ℚ))

def smooth (p t i : ℕ) [Fact p.Prime] : ZMod p :=
  1/((t:ZMod p)-↑i) - 1/((t:ZMod p)-↑(half p i))/2

lemma smooth_red {m i j : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : m < p)
    (hi : i ≤ m) (hj : j ∈ safe m p) : Red (effect j i) (smooth p j i) := by
  have h := mem_Icc.mp hj
  have hh := index_half hp h2 (hi.trans_lt hm)
  have hne : (2:ZMod p) ≠ 0 := by
    simpa using cast_ne (p:=p) h2 hp.pos (by decide)
  have h1 := sub_ne_zero.mpr (cast_ne (p:=p) (by omega : j < p) (hi.trans_lt hm) (by omega))
  have hlt : half p i < j := by unfold half;split <;> omega
  have h3 := sub_ne_zero.mpr (cast_ne (p:=p) (by omega : j < p) hh.1 hlt.ne')
  have he : (↑(2*j:ℕ):ZMod p)-↑i = 2*((j:ZMod p)-↑(half p i)) := by
    rw [mul_sub,hh.2.2];push_cast;rfl
  have hv := (nat_red (p:=p) (2*j)).sub (nat_red i)
  rw [he] at hv
  unfold effect smooth
  rw [div_div,mul_comm ((j:ZMod p)-↑(half p i))]
  exact (Red.one.div ((nat_red _).sub (nat_red _)) h1).sub
    (Red.one.div hv (mul_ne_zero hne h3))

lemma pole_cast {m j : ℕ} :
    (↑(pole m p j):ZMod p) = ↑j := by unfold pole;split <;> simp

lemma single_red {m i j : ℕ} (hi : i ≤ m) (hm : m < p) (hj : j ∈ tailNodes m p) :
    Red ((p:ℚ)/((pole m p j:ℚ)-i)) (if i=j then (1:ZMod p) else 0) := by
  have hh := mem_Icc.mp hj
  split
  · subst j
    simp only [pole,ite_eq_left hi,Nat.cast_add,add_sub_cancel_right]
    rw [div_self (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℚ) ≠ 0)]
    exact Red.one
  · rename_i he
    have h := (nat_red (p:=p) (pole m p j)).sub (nat_red i)
    rw [pole_cast] at h
    simpa only [zero_div] using p_red.div h
      (sub_ne_zero.mpr (cast_ne (by omega) (hi.trans_lt hm) (Ne.symm he)))

lemma double_red {m i j : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hi : i ≤ m) (hm : m < p) (hj : j ∈ tailNodes m p) :
    Red ((p:ℚ)/(↑(2*pole m p j:ℕ)-(i:ℚ)))
      (if half p i = j then rate m p i else (0:ZMod p)) := by
  have hh := mem_Icc.mp hj
  have hs := index_half hp (by omega) (hi.trans_lt hm)
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using cast_ne (p:=p) (by omega : 2 < p) hp.pos (by decide)
  split
  · rename_i he
    subst j
    have hn : (p:ℚ) ≠ 0 := by positivity
    have hx := hs.2.1
    unfold pole rate
    split
    · split
      · rename_i he
        rw [turn,ite_eq_left he,add_zero] at hx
        have h : (↑(2*(p+half p i):ℕ):ℚ)-i = 2*(p:ℚ) := by
          rw [show 2*(p+half p i)=2*p+i by omega];push_cast;ring
        rw [h,show (p:ℚ)/(2*p) = 1/2 by field_simp]
        exact Red.one.div (by simpa using nat_red (p:=p) 2) h2
      · rename_i he
        rw [turn,ite_eq_right he] at hx
        have h : (↑(2*(p+half p i):ℕ):ℚ)-i = 3*(p:ℚ) := by
          rw [show 2*(p+half p i)=3*p+i by omega];push_cast;ring
        rw [h,show (p:ℚ)/(3*p) = 1/3 by field_simp]
        exact Red.one.div (by simpa using nat_red (p:=p) 3)
          (by simpa using cast_ne (p:=p) h3 hp.pos (by decide))
    · have h : 2*half p i = p+i := by unfold turn at hx;split at hx <;> omega
      rw [h,Nat.cast_add,add_sub_cancel_right,div_self hn]
      exact Red.one
  · rename_i he
    have h := (nat_red (p:=p) (2*pole m p j)).sub (nat_red i)
    rw [Nat.cast_mul (α:=ZMod p),Nat.cast_ofNat,pole_cast,← hs.2.2,← mul_sub] at h
    simpa only [zero_div] using p_red.div h
      (mul_ne_zero h2 (sub_ne_zero.mpr (cast_ne (by omega) hs.1 (Ne.symm he))))

lemma pole_red {m i j : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hi : i ≤ m) (hm : m < p) (hj : j ∈ tailNodes m p) :
    Red ((p:ℚ)*effect (pole m p j) i)
      ((if i=j then (1:ZMod p) else 0) - if half p i = j then rate m p i else 0) := by
  rw [effect,mul_sub,mul_one_div,mul_one_div]
  exact (single_red hi hm hj).sub (double_red hp h3 hi hm hj)

end
end Moments.Cycles
