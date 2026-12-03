import Lean

open Lean Elab Term

namespace AME86.TritCandidate

/-- Coefficients of 1 and ω, in the checked-in physical tensor. -/
private def parseRow (s : String) : Option (List Int) :=
  ((s.splitOn " ").filter (fun t => !t.isEmpty)).mapM String.toInt?

/-- Elaborate the source literal into integer numerals for kernel reduction. -/
elab "coefficientRows " source:term : term => do
  let e ← elabTerm source (some (mkConst ``String))
  let .lit (.strVal data) ← Lean.Meta.whnf e | throwError "expected a string literal"
  let some rows := ((data.splitOn "\n").filter (fun t => !t.isEmpty)).mapM parseRow
    | throwError "invalid integer table"
  return toExpr rows

private def table : List (List Int) :=
  coefficientRows (include_str "../trit_opt_coefficients.txt")

private def rowNorm : List Int → Int
  | a :: b :: tail => a*a - a*b + b*b + rowNorm tail
  | _ => 0

def coefficientSummary : Nat × Bool × Int :=
  let rows := table
  (rows.length, rows.all (fun row => row.length == 18),
    (rows.map rowNorm).sum)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coefficientSummary_exact :
    coefficientSummary = (256, true, 9001455) := by decide +kernel

end AME86.TritCandidate

#print axioms AME86.TritCandidate.coefficientSummary_exact
