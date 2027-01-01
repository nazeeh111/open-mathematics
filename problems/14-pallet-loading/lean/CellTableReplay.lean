import CellCached

/-! Numerical replay on side orders, without interior tile inputs. -/
namespace PalletLoading.Cells.Section.TableReplay

def readTape (r : Array ℕ) (i : ℕ) : Tape × ℕ :=
  let n := r[i+5]!
  let contacts := (List.range n).map fun k =>
    let j := i + 6 + 3*k
    Contact.mk ⟨r[j]! == 1,r[j+1]!,false⟩ r[j+2]!
  let low : Corner := ⟨r[i]!,r[i+1]!⟩
  let high : Corner := ⟨r[i+2]!,r[i+3]!⟩
  (⟨low,high,contacts,r[i+4]! == 1⟩, i + 6 + 3*n)

def parse (r : Array ℕ) : Frame × ℕ :=
  let (west,l) := readTape r 4
  let (east,m) := readTape r l
  let (south,k) := readTape r m
  let (north,j) := readTape r k
  (⟨[],west,east,south,north⟩,j)

def answer (r : Array ℕ) : List ℤ :=
  let (frame,atMask) := parse r
  let a := r[0]!
  let b := r[1]!
  let W := r[2]!
  let H := r[3]!
  let V : Board := fun x y => r[atMask + x + W*y]!
  if atMask + W*H != r.size then [] else
  [false,true].flatMap fun t =>
    let slots := reconstructedCache a b W H V frame t
    (List.range (other a b t)).flatMap fun i =>
      (List.range (width a b t)).map fun j => slots.read i j

end PalletLoading.Cells.Section.TableReplay

open PalletLoading.Cells.Section.TableReplay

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
    (← IO.getStdout).flush
