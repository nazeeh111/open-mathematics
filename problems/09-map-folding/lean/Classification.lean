import UniformReduction
import UniformVerifier
import Tabulated

/-!
Uniform reduction and certificate verification for unrestricted
flat foldability in the explicit three-row input model.

An input is a list of signed triples with arbitrary natural names.
The target word contains exactly one binary digit per unit crease.
The rank array is a witness only. The expressions and polynomial
bounds do not depend on the size of the input.

Cost here is the bounded arithmetic cost in BoundedCode.lean.
The conversion to a bit machine and the classical complexity of
three-literal satisfiability are arguments in the paper.
-/
namespace ThreeRows
open Bounded

theorem uniform_classification :
    ∃ (print : Printer) (check : Code) (p q : Poly),
      (∀ f : Source.Input,
        let w := print.run (formulaTape f)
        print.cost (formulaTape f) ≤ p.atN (f.length+1) ∧
        w = Source.compile f ∧
        w.size ≤ 6300 * (4*f.length+1)^2 ∧
        (∀ b ∈ w, b = 0 ∨ b = 1) ∧
        (Source.satisfiable f ↔ accepts w)) ∧
      (∀ w : Array Nat,
        (∀ z, check.cost (initial (witnessTape w z)) ≤ q.atN w.size ∧
          (check.val (initial (witnessTape w z)) = 1 ↔ Witness.verify w z = true)) ∧
        (accepts w ↔ ∃ z : Array Nat, z.size ≤ 2*w.size ∧
          (∀ a ∈ z, a < z.size) ∧ check.val (initial (witnessTape w z)) = 1)) ∧
      (∀ w : Array Nat, accepts w ↔ Source.satisfiable (ToSAT.fromWord w)) := by
  obtain ⟨print,p,h⟩ := polynomial_reduction
  obtain ⟨check,q,k⟩ := polynomial_verifier
  exact ⟨print,check,p,q,h,k,ToSAT.reverse_reduction⟩

/-- The program used by CompileGrid computes this exact word. -/
theorem Tabulated.compile_eq (s : Source.Input) :
    Tabulated.compile s = Source.compile s :=
  Tabulated.word_eq _

theorem Tabulated.reduction (s : Source.Input) :
    Source.satisfiable s ↔ accepts (Tabulated.compile s) := by
  rw [Tabulated.compile_eq]
  exact Source.compile_iff s

end ThreeRows
