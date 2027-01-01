import MarkedBitExample

/-! Differential driver for bit streams. The view metadata is the
geometric information computed outside the projection codec. -/
namespace PalletLoading.Marked.Serial.Driver
open Lines

def getView (v : Array ℕ) (i : ℕ) : View × ℕ :=
  let j := i+4+v[i+3]!
  (⟨v[i]!,v[i+1]!, (v.extract (i+4) j).toList, v[i+2]! == 1⟩,j)

def getViews (v : Array ℕ) (i : ℕ) : ℕ → List View × Data
  | 0 => ([], (v.extract i v.size).toList.map (· == 1))
  | n+1 =>
    let (r,j) := getView v i
    let (rs,bs) := getViews v j n
    (r::rs,bs)

def coord (u : Origins) := u.length :: u.flatMap (fun p => [p.1,p.2])

def emitted (a b t : ℕ) : List View → List Profile → List ℕ
  | [], _ => []
  | r::rs, vs =>
    if r.marked then
      match vs with
      | [] => [0]
      | v::tail =>
        let (x,y) := recoverOrigins a b t ⟨r.lo,v,true⟩
        [t] ++ coord x ++ coord y ++ emitted a b (t+1) rs tail
    else emitted a b (t+1) rs vs

def result (a b : ℕ) (shapes : List View) (out : Option (List Profile × Data)) : List ℕ :=
  match out with
  | none => [0]
  | some (profiles,tail) =>
    [1,tail.length] ++ tail.map Bool.toNat ++ [profiles.length] ++ emitted a b 0 shapes profiles

def run : List ℕ → List ℕ
  | 0::a::b::d::H::n::u =>
    let (vs,bs) := getViews u.toArray 0 n
    result a b vs (read a b d (H/(a*b)) 0 startView beginSweep vs bs)
  | 1::a::b::d::W::H::K::n::u =>
    let v := u.toArray
    let B : Fin n → Box := fun k =>
      let j := W+4*k.val
      ⟨v[j]!,v[j+1]!,v[j+2]!,v[j+3]!⟩
    let pick := fun i => v[i]! == 1
    let tape := (u.drop (W+4*n)).map (· == 1)
    let vs := (columns B a b W H pick).map (view a b)
    let encoded := payload B a b W H d pick
    [encoded.length] ++ encoded.map Bool.toNat ++
      result a b vs (readBoard a b W H d K pick tape)
  | 2::u => [(Demo.accepted (u.map (· == 1))).toNat]
  | _ => [0]

end PalletLoading.Marked.Serial.Driver

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let nums ← (row.trim.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some v => pure v
      | none => throw (IO.userError "invalid replay integer")
    let output := PalletLoading.Marked.Serial.Driver.run nums
    IO.println (String.intercalate " " (output.map toString))
