import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
Replay an external LRAT certificate with Lean's proven-sound checker.
Usage: lean --run CheckGuardLRAT.lean FORMULA.cnf PROOF.lrat
The DIMACS reader preserves clause IDs and maps variable v to v-1,
undoing the shift used by Std.Sat.CNF.dimacs.
-/

namespace MapFolding.CheckGuardLRAT

open Std.Sat
open Std.Tactic.BVDecide

def parseDimacs (text : String) : Except String (CNF Nat) := do
  let mut header : Option (Nat × Nat) := none
  let mut remaining : CNF.Clause Nat := []
  let mut clauses : CNF Nat := []
  for line in text.splitOn "\n" do
    let tokens := (line.split Char.isWhitespace).filter (· != "")
    match tokens with
    | [] | "c" :: _ => pure ()
    | "p" :: rest =>
      if header.isSome then
        throw "repeated DIMACS header"
      match rest with
      | ["cnf", vars, count] =>
        match vars.toNat?, count.toNat? with
        | some vars, some count => header := some (vars, count)
        | _, _ => throw "DIMACS header counts must be natural numbers"
      | _ => throw "expected a DIMACS header of the form 'p cnf VARIABLES CLAUSES'"
    | tokens =>
      let some (vars, _) := header | throw "DIMACS data before its header"
      for token in tokens do
        let some lit := token.toInt? | throw s!"invalid DIMACS literal '{token}'"
        if lit == 0 then
          clauses := remaining.reverse :: clauses
          remaining := []
        else
          if lit.natAbs > vars then
            throw s!"DIMACS variable {lit.natAbs} exceeds declared bound {vars}"
          remaining := (lit.natAbs - 1, lit > 0) :: remaining
  let some (_, count) := header | throw "missing DIMACS header"
  if !remaining.isEmpty then
    throw "unterminated DIMACS clause"
  if clauses.length != count then
    throw s!"DIMACS header declares {count} clauses but parsed {clauses.length}"
  return clauses.reverse

/-- Accept only if the parsed LRAT proof verifies against the parsed CNF. -/
def checkInput (dimacs : String) (proof : ByteArray) : Except String (CNF Nat) :=
  match parseDimacs dimacs with
  | .error message => .error message
  | .ok cnf =>
    match LRAT.parseLRATProof proof with
    | .error message => .error message
    | .ok actions =>
      if LRAT.check actions cnf then .ok cnf else .error "LRAT certificate rejected"

theorem accepted_unsat {dimacs : String} {proof : ByteArray} {cnf : CNF Nat}
    (h : checkInput dimacs proof = .ok cnf) : cnf.Unsat := by
  cases hCNF : parseDimacs dimacs with
  | error message => simp [checkInput, hCNF] at h
  | ok parsed =>
    cases hLRAT : LRAT.parseLRATProof proof with
    | error message => simp [checkInput, hCNF, hLRAT] at h
    | ok actions =>
      by_cases ok : LRAT.check actions parsed = true
      · simp [checkInput, hCNF, hLRAT, ok] at h
        subst cnf
        exact LRAT.check_sound actions parsed ok
      · simp [checkInput, hCNF, hLRAT, ok] at h

end MapFolding.CheckGuardLRAT

def main (args : List String) : IO UInt32 := do
  let [formulaPath, proofPath] := args
    | IO.eprintln "Usage: CheckGuardLRAT FORMULA.cnf PROOF.lrat"; return (2 : UInt32)
  try
    let formula ← IO.FS.readFile formulaPath
    let proof ← IO.FS.readBinFile proofPath
    match MapFolding.CheckGuardLRAT.checkInput formula proof with
    | .ok cnf =>
      IO.println s!"LRAT verified UNSAT ({cnf.length} clauses)"
      return (0 : UInt32)
    | .error message =>
      IO.eprintln message
      return (1 : UInt32)
  catch err =>
    IO.eprintln err
    return (2 : UInt32)
