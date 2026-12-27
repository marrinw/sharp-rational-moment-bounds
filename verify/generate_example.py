"""Generate a restricted example whose full statement is checked independently in Lean."""
from construct import example
from pathlib import Path
w,x = example(3)
assert x.numerator==1
out = Path(__file__).resolve().parents[1] / 'lean' / 'Moments' / 'Example.lean'
with out.open("w") as f:
    f.write("""module
public import Moments.Denominator

@[expose] public section
open Finset
namespace Moments

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def sample : Vec := fun v => ([
  """)
    f.write(",\n  ".join(str(w.get(i,0)) for i in range(97)))
    f.write(f"""] : List ℤ)[v]?.getD 0

theorem sample_J : J 96 sample = 1/{x.denominator} := by decide +kernel

theorem sample_mass : Q 96 sample = {sum(w.values())} := by decide +kernel

theorem sample_height : height 96 sample < 2^549 := by decide +kernel

theorem sample_ok : Admissible 96 18 sample where
  support i _ h := by
    have c : ∀ j : Fin 19, sample j = 0 := by decide +kernel
    exact c ⟨i,by omega⟩
  moments i h := by
    have c : ∀ j : Fin 19, S 96 j sample = 0 := by decide +kernel
    exact c ⟨i,by omega⟩
  logs p hp := by
    by_cases h : p ≤ 96
    · have c : ∀ j : Fin 97, (j:ℕ).Prime → L 96 j sample = 0 := by decide +kernel
      exact c ⟨p,by omega⟩ hp
    · apply sum_eq_zero
      intro i hi
      rw [Nat.factorization_eq_zero_of_lt ((mem_Icc.mp hi).2.trans_lt (by omega))]
      simp

end Moments
""")
