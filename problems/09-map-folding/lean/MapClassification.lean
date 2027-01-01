import RAMSafety
import RAMExact

/-!
# Two rows and three rows on explicit mountain-valley words

Start here for the joint statement. The languages are defined in
TwoRows.lean by an existential positive width and a permutation of
the squares. Neither a proposed stack nor auxiliary markers are input.

The operation count is for the finite instruction trees in RAMCode
and the controller in RAMSchedule. The two complexity classes use
the same one-tape definitions at both heights.
-/
namespace TwoRows
open Morgan Morgan.Chart ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau

/-- The timed program has the same answer as the ordinary executable,
    even when the input length fails to describe a rectangle. -/
theorem same_decision (w : Word) : (RAM.parser.timed w).value = Chart.accepts w := by
  rw [RAM.Program.result,RAM.Program.finite_eq,RAM.refines,Flat.same_answer]

/-- In terms of the number of columns.
    The capacity counts the prefix and chart arrays together. -/
theorem column_bounds :
    ∃ C : Nat, ∀ (n : Nat) (w : Word), 0<n → w.size=3*n-2 →
      (RAM.parser.timed w).steps ≤ C*n^3 ∧
      RAM.Program.capacity w = 8*n^2+6*n+1 := by
  obtain ⟨c,h⟩ := RAM.recognition
  refine ⟨c*3^3,fun n w pos len => ?_⟩
  have q : Packed.columns w=n := by unfold Packed.columns;omega
  constructor
  · have a : (w.size+1)^3 ≤ (3*n)^3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_assoc,←Nat.mul_pow]
    exact Nat.le_trans (h w).2.1 (Nat.mul_le_mul_left _ a)
  have cap := Flat.payload w
  dsimp only at cap
  rw [(Flat.sizes _ _ _).1,(Flat.sizes _ _ 0).2,q] at cap
  rw [RAM.Program.capacity,RAM.span,RAM.m,q,Nat.succ_mul]
  exact cap

/-- No separation assumption. The equivalence with P = NP is part of
    the three-row result. The final conjunct concerns the word RAM. -/
theorem dichotomy :
    Deterministic (paperLanguage 2) ∧ NPComplete (paperLanguage 3) ∧
    (Deterministic (paperLanguage 3) ↔ ∀ L, Deterministic L ↔ Nondeterministic L) ∧
    ∃ C : Nat, ∀ w : Word,
      ((RAM.parser.timed w).value = true ↔ paperLanguage 2 w) ∧
      (RAM.parser.timed w).steps ≤ C*(w.size+1)^3 ∧
      RAM.Program.capacity w ≤ 15*(w.size+1)^2 ∧
      RAM.parser.bits w = 2*(w.size+1).log2+10 ∧
      RAM.Program.capacity w < 2^(RAM.parser.bits w) :=
  ⟨finite_classification.1,finite_classification.2.1,finite_classification.2.2,
    RAM.recognition⟩

#print axioms same_decision
#print axioms column_bounds
#print axioms dichotomy
end TwoRows
