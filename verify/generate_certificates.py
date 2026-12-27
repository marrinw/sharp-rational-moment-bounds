"""Regenerate the witnesses and the kernel-checked finite lemma."""
from pathlib import Path
from check_simplex_small_J import short

out = Path(__file__).resolve().parents[1] / 'lean' / 'Moments' / 'Short.lean'
header = """module
public import Moments.Denominator

@[expose] public section
/-! Short vectors with all the actual rational equations, verified in the kernel. -/
open Finset
namespace Moments.Short
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

def bound (a : ℕ) := if a = 1 then 9 else if a = 2 then 12 else 16*a/3

def Solves (a : ℕ) (w : Vec) : Prop :=
  Admissible (bound a) a w ∧ Q (bound a) w = 0 ∧ J (bound a) w ≠ 0

lemma certify (a : ℕ) (w : Vec)
    (support : ∀ j : Fin (a+1), w j = 0)
    (mom : ∀ j : Fin (a+1), S (bound a) j w = 0)
    (log : ∀ j : Fin (bound a+1), (j:ℕ).Prime → L (bound a) j w = 0)
    (mass : Q (bound a) w = 0) (nonzero : J (bound a) w ≠ 0) : Solves a w := by
  refine ⟨⟨fun i _ h => support ⟨i,by omega⟩,fun i h => mom ⟨i,by omega⟩,?_⟩,mass,nonzero⟩
  intro p hp
  by_cases h : p ≤ bound a
  · exact log ⟨p,by omega⟩ hp
  · apply sum_eq_zero
    intro i hi
    rw [Nat.factorization_eq_zero_of_lt ((mem_Icc.mp hi).2.trans_lt (by omega))]
    simp

"""
with out.open('w') as f:
    f.write(header)
    for a in range(1,24):
        v,J = short(a)
        coeffs = ",\n  ".join(str(v.get(i,0)) for i in range(max(v)+1))
        f.write(f"def w{a} : Vec := fun v => ([\n  {coeffs}] : List ℤ)[v]?.getD 0\n")
        f.write(f"theorem check{a} : Solves {a} w{a} := by\n  apply certify <;> decide +kernel\n\n")
    f.write("theorem short_cases (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 23) :\n"
            "    ∃ w, Solves a w := by\n  match a with\n")
    for i in range(1,24):
        f.write(f"  | {i} => exact ⟨w{i}, check{i}⟩\n")
    f.write("  | 0 => omega\n  | _+24 => omega\n\nend Moments.Short\n")
