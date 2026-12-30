import PowerTest

/-!
Supply expected bit tables as numeral literals. These are elaboration
helpers. Every use of an output table in a theorem separately checks it
against the original input mask by kernel reduction.
-/

namespace UniversalInvolutionGroup.PC.Power.Sample

open Lean Batch

def expectedTree (v : Array Nat) (lo hi : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``leaf) (mkRawNatLit v[lo]!)
  | depth+1 =>
    if lo+1 < hi then
      let mid := (lo+hi)/2
      mkApp3 (mkConst ``split) (mkRawNatLit mid)
        (expectedTree v lo mid depth) (expectedTree v mid hi depth)
    else mkApp (mkConst ``leaf) (mkRawNatLit v[lo]!)

def lookup (a : Block) (i : Nat) := a.columns[i]!

def quick (s : Factors) : Array Nat := Id.run do
  let z := collectBatch s
  let mut cols := Array.replicate 268 0
  for (i,b) in z.1 ++ z.2 do
    cols := cols.modify i.val (fun a => b ^^^ a)
  return cols

def expected (s : Factors) :=
  expectedTree (quick s) 0 268 9

elab "unaryResult%" : term => do
  return expected (sqList (unaryCols (lookup (generate 1 9 true))))

elab "binaryResult%" : term => do
  let mid := quick (commList (binaryCols (lookup (generate 2 10 true))))
  return expected (sqList (fun i => mid[i.val]!))

end UniversalInvolutionGroup.PC.Power.Sample
