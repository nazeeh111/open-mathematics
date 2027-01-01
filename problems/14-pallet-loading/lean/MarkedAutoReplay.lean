import MarkedKernel

/-! Numeric replay of the automatic column selection and final physical
gate. The supplied grid list contains the tested completion. -/
namespace PalletLoading.Marked.Serial.Trial
open Lines

def boxAt (data : Array ℕ) (j : ℕ) : Box :=
  ⟨data[j]!,data[j+1]!,data[j+2]!,data[j+3]!⟩

def vector (u : List ℕ) := u.length :: u

def pointsOut (u : Origins) := u.length :: u.flatMap (fun z => [z.1,z.2])

def reveal (P : Waste.Board) (marked : List ℕ) (ps : List Profile) : List ℕ :=
  (marked.zip ps).flatMap fun pair =>
    let (x,y) := recoverOrigins P.a P.b pair.1 ⟨0,pair.2,true⟩
    pair.1 :: (pointsOut x ++ pointsOut y)

def board (A B u v n : ℕ) : List ℕ :=
  let k := Waste.parameter A B u v n
  let d := Waste.fieldBits k
  match Waste.kernel A B u v n with
  | .yes => [1,k,d]
  | .no => [0,k,d]
  | .search p => [2,k,d,p.W,p.H,p.a,p.b,p.n]

def simulate (A B u v n : ℕ) (raw : List ℕ) : List ℕ :=
  let k := Waste.parameter A B u v n
  let d := Waste.fieldBits k
  let data := raw.toArray
  match Waste.kernel A B u v n with
  | .yes => [1]
  | .no => [0]
  | .search p =>
    let src := fun i : Fin p.n => boxAt data (4*i.val)
    let out := (List.range p.n).map (fun i => boxAt data (4*p.n + 4*i))
    let code := (raw.drop (8*p.n)).map (· == 1)
    let marked := marksFor src p.a p.b p.W p.H
    let enc := payload src p.a p.b p.W p.H d marked
    let runTest := fun cs gs => (verify A B u v n cs (fun _ _ _ => some gs)).toNat
    let tests := [runTest code out,runTest (code ++ [false]) out,
      runTest [] out,runTest code out.tail,runTest code (out ++ out)]
    let result := match proposeRows p k code with
      | none => [0]
      | some (coords,rows) =>
        let ids := (List.range p.W).filter (touched coords)
        [1] ++ pointsOut coords ++ [rows.length] ++ reveal p ids rows
    [2] ++ vector (enc.map Bool.toNat) ++ tests ++ result

def run : List ℕ → List ℕ
  | 0::A::B::u::v::n::[] => board A B u v n
  | 1::A::B::u::v::n::t => simulate A B u v n t
  | _ => []

end PalletLoading.Marked.Serial.Trial

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let nums ← (row.trim.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some v => pure v
      | none => throw (IO.userError "invalid replay integer")
    let output := PalletLoading.Marked.Serial.Trial.run nums
    IO.println (String.intercalate " " (output.map toString))
