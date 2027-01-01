import MarkedComplete

/-! The caller supplies the original five integers, a binary record
and, for encoder comparison only, the source tiles on the kernel.
Completion uses the proved finite reference solver with no caller hint. -/
namespace PalletLoading.Marked.Serial.Whole
open Lines

def packBox (v : Array ℕ) (i : ℕ) : Box :=
  let j := 4*i
  ⟨v[j]!,v[j+1]!,v[j+2]!,v[j+3]!⟩

def result (v : List Box) : List ℕ :=
  v.length :: v.flatMap (fun q => [q.x,q.y,q.w,q.h])

def replay (A B u v n : ℕ) (xs : List ℕ) : List ℕ :=
  let k := Waste.parameter A B u v n
  let d := Waste.fieldBits k
  let arr := xs.toArray
  let run := fun bs => (accept A B u v n bs).toNat
  match Waste.kernel A B u v n with
  | .yes => [1,run [],run [true]]
  | .no => [0,run [],run [true]]
  | .search P =>
    let src := fun i : Fin P.n => packBox arr i.val
    let sel := marksFor src P.a P.b P.W P.H
    let written := payload src P.a P.b P.W P.H d sel
    let bits := (xs.drop (4*P.n)).map (· == 1)
    let more := match unpack P k bits with
      | some (z,rows) =>
        match useSolver solve P z rows with
        | none => [0]
        | some out => result out
      | none => [0]
    [2,P.W,P.H,P.a,P.b,P.n,k,d,allowance A B u v n,written.length] ++
      written.map Bool.toNat ++
      [run bits,run [],run (bits ++ [true]),run (bits.dropLast)] ++ more

def run : List ℕ → List ℕ
  | 0::A::B::u::v::n::[] =>
    let k := Waste.parameter A B u v n
    let d := Waste.fieldBits k
    match Waste.kernel A B u v n with
    | .yes => [1]
    | .no => [0]
    | .search p => [2,p.W,p.H,p.a,p.b,p.n,k,d]
  | 1::A::B::u::v::n::xs => replay A B u v n xs
  | 2::A::B::u::v::n::xs => [(accept A B u v n (xs.map (· == 1))).toNat]
  | _ => []

end PalletLoading.Marked.Serial.Whole

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let vs ← (row.trim.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some v => pure v
      | none => throw (IO.userError "invalid replay integer")
    let output := PalletLoading.Marked.Serial.Whole.run vs
    IO.println (String.intercalate " " (output.map toString))
