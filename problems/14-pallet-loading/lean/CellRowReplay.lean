import CellRows

/-! Numeric replay of actual windows and prescribed contact orders. -/
namespace PalletLoading.Cells.Section.Replay

def readTape (r : Array ℕ) (i : ℕ) : Tape × ℕ :=
  let n := r[i+5]!
  let contacts := (List.range n).map fun k =>
    let j := i + 6 + 3*k
    Contact.mk ⟨r[j]! == 1,r[j+1]!,false⟩ r[j+2]!
  let low : Corner := ⟨r[i]!,r[i+1]!⟩
  let high : Corner := ⟨r[i+2]!,r[i+3]!⟩
  (⟨low,high,contacts,r[i+4]! == 1⟩, i + 6 + 3*n)

def readFrame (r : Array ℕ) : Frame × ℕ :=
  let n := r[4]!
  let whole := (List.range n).map fun k =>
    let i := 5+3*k
    Inner.mk r[i]! r[i+1]! (r[i+2]! == 1)
  let (west,l) := readTape r (5+3*n)
  let (east,m) := readTape r l
  let (south,k) := readTape r m
  let (north,j) := readTape r k
  (⟨whole,west,east,south,north⟩,j)

def answer (r : Array ℕ) : List ℕ :=
  let (frame,n) := readFrame r
  let a := r[0]!
  let b := r[1]!
  let H := r[3]!
  if n != r.size then [] else
  (List.range H).flatMap fun y =>
    let row := computeItems a b H y frame
    [y, (isBlank a b y frame).toNat, computeEnd a b y frame.west,
      computeEnd a b y frame.east, row.length] ++
      row.flatMap fun f => [f.kind.toNat, f.start, f.extra.toNat]

end PalletLoading.Cells.Section.Replay

open PalletLoading.Cells.Section.Replay

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let raw ← input.getLine
    if raw.isEmpty then break
    let row ← (raw.trim.splitOn " ").mapM fun t =>
      match t.toNat? with
      | some v => pure v
      | none => throw (IO.userError "invalid number")
    IO.println (String.intercalate " " ((answer row.toArray).map toString))
