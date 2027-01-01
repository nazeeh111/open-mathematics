import LeastLift

/-! To run a differential audit, use audit_least_lean.py.
An input line is a numerical operation code followed by its arguments. -/

namespace PalletLoading.Least.Replay

def fields (z : Instance) : List Int := [z.W,z.H,z.sides.x,z.sides.y]

def solve (A B u v n F : Nat) : List Int :=
  let I := normalized A B u v
  let (p,r) := parents I
  let c := mid p r
  let C := tight I c
  let L := tight I p
  let R := tight I r
  let sp := smallRatio I F
  fields C ++ fields L ++ fields R ++
    [waste C n,mixed I n c p,waste L n,mixed I n c r,waste R n,
     if test I n then 1 else 0] ++ fields sp

def request : List Nat → Option (List Int)
  | [0,A,B,u,v,n,F] => some (solve A B u v n F)
  | [1,a,b,c,d,x] => some [wall ⟨a,b⟩ ⟨c,d⟩ x]
  | [2,a,b,c,d,x,y,p,q,f] =>
    let h := move ⟨a,b⟩ ⟨c,d⟩ ⟨x,y,p,q,decide (f=1)⟩
    some [h.x,h.y,h.width ⟨c,d⟩,h.height ⟨c,d⟩,h.cols,h.rows]
  | _ => none

end PalletLoading.Least.Replay

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let ln ← stream.getLine
    if ln.isEmpty then break
    let some xs := (ln.trim.splitOn " ").mapM String.toNat?
      | throw (IO.userError "expected natural numbers")
    let some out := PalletLoading.Least.Replay.request xs
      | throw (IO.userError "unexpected operation or arity")
    IO.println (String.intercalate " " (out.map toString))
