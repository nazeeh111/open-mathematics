import VisibleCuts

/-! Differential test adapter. Each line gives two lists of runs, separated
by |. Each run consists only of the two visible bounding boxes, with
four original anchor coordinates per box. No erased targets are read. -/
open PalletLoading.ForcedCrossing

def parseBox (s : String) : Option Box := do
  let v ← (s.splitOn " ").mapM String.toNat?
  let [x,u,y,z] := v | none
  return ⟨⟨x,u⟩,⟨y,z⟩⟩

def parseRun (axis : Bool) (s : String) : Option Run := do
  let a ← (s.splitOn ",").mapM parseBox
  let [fst,last] := a | none
  return endpointsOnly axis fst last

def swapRun (r : Run) : Run :=
  {r with box := fun i => ⟨(r.box i).y,(r.box i).x⟩}

def replay (num : ℕ) (line : String) : IO Unit := do
  let [row,col] := line.splitOn "|" | throw (IO.userError "axes")
  let some rows := (row.splitOn ";").mapM (parseRun true) | throw (IO.userError "rows")
  let some cols := (col.splitOn ";").mapM (parseRun false) | throw (IO.userError "columns")
  let R := fun i : Fin rows.length => rows.get i
  let Q := fun j : Fin cols.length => cols.get j
  for i in List.finRange rows.length do
    for j in List.finRange cols.length do
      if Candidate (R i) (Q j) then
        let rowRank := position (R i) Q j
        let colRank := position (swapRun (Q j)) (fun x => swapRun (R x)) i
        let rowCount := (neighbors (R i) Q).card
        let colCount := (neighbors (swapRun (Q j)) (fun x => swapRun (R x))).card
        let h := ((R i).body.hi-(R i).body.lo)/rowCount
        let w := ((Q j).body.hi-(Q j).body.lo)/colCount
        let x := (Q j).body.lo+colRank*w
        let y := (R i).body.lo+rowRank*h
        IO.println s!"{num} {i.val} {j.val} {rowCount} {colCount} {rowRank} {colRank} {x} {y} {w} {h}"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    replay n line.trim
    n := n+1
