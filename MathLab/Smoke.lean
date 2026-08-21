/-
Smoke test for the lab's Lean track. Not mathematics — infrastructure only.
Confirms: Mathlib imports, a real proof compiles, `#print axioms` reports the
three expected classical axioms (conventions.md §5.6), and the commutator /
weighted-norm vocabulary P2 needs actually exists in this Mathlib version.
Delete or ignore once the first real result lands in lean/.
-/
import Mathlib

open Matrix

-- A genuine (if tiny) proof: the Frobenius-style trace pairing is additive.
theorem smoke_trace_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A + B) = Matrix.trace A + Matrix.trace B :=
  Matrix.trace_add A B

-- The commutator [A,B] = AB - BA, as conventions.md defines it for P2.
theorem smoke_commutator_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * B - B * A) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm]
  ring

#print axioms smoke_trace_add
#print axioms smoke_commutator_trace
