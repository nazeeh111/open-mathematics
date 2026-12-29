import CutWitness

/-! Runtime exercises of the same typed reader. Quantification over
other programs is proved separately in CutPrograms. -/

open PalletLoading.ChainRuns PalletLoading.Cuts

private def exercise (d J r : ℕ) : IO Unit := do
  let b := 3*d+1
  let W := 3*J*b+1
  let H := 3*b+r
  let n := J*H
  let p := twoMoveProgram W H d
  let result := PalletLoading.ChainRuns.read W H 3 b p
  unless result == some ⟨W,H,n,1⟩ do
    throw (IO.userError s!"incorrect summary on {d}, {J}, {r}")
  let checks := [
    verify W H 3 b n p,
    verify W H 3 b n p (some 1),
    !(verify W H 3 b n p (some 0)),
    !(verify W H 3 b (n+1) p),
    verify W H 3 b 1 p,
    !(verify W H 3 b 0 p),
    verify (7*W+1) (7*H+6) (7*b) 21 n p,
    !(verify (7*W+1) (7*H+6) (7*b) 21 (n+1) p)]
  unless checks.all id do
    throw (IO.userError s!"incorrect decisions on {d}, {J}, {r}")
  if W=43 ∧ H=26 then
    IO.println s!"43 by 26 capacity {n} verified with 2 runs and depth 1"

def main : IO Unit := do
  let mut count := 0
  for d in [2:61] do
    for J in [1,2,3,5] do
      for j in [0:d] do
        exercise d J (3*j+2)
        count := count+1
  let d := (2:ℕ)^256
  for J in [1,2^4096] do
    for r in [2,3*d-1] do
      exercise d J r
      count := count+1
  unless count=7320 do
    throw (IO.userError "incomplete replay")
  IO.println s!"Checked {count} summaries and {8*count} Boolean decisions"
