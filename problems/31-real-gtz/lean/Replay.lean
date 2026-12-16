import GTZ.Grid

/-!
Separate native replay. Its output is never imported into a Lean proof.
-/
open GTZ Grid

def testA : Box := Vector.ofFn fun i =>
  if i = 0 then ⟨N,N⟩ else if i.val < 10 then ⟨745355,745356⟩ else ⟨0,0⟩

def testB : Box := Vector.ofFn fun i =>
  if i.val < 4 then ⟨N,N⟩ else if [5,6,8,9,15,19].contains i then ⟨790569,790570⟩
  else if i = 16 ∨ i = 18 then ⟨-790570,-790569⟩ else ⟨0,0⟩

def testC : Box := Vector.ofFn fun i =>
  if i = 0 then ⟨N,N⟩ else if [1,2,4,5].contains i then ⟨838525,838526⟩
  else if [3,6,7,8].contains i then ⟨790569,790570⟩
  else if i = 11 ∨ i = 15 then ⟨-625000,-625000⟩
  else if i = 12 ∨ i = 14 then ⟨625000,625000⟩ else ⟨0,0⟩

def accepted (v : Box) (s : Shape) : Bool :=
  match contract v 5 with
  | none => false
  | some w => accepts w s

def controls (t : Nat) : Bool :=
  accepted testA .a && accepted testB (.brow 0 0) && accepted testC (.c 2 2) &&
  !(terminal (put testA 1 ⟨600000,600000⟩)) &&
  terminal (put testA 11 ⟨-2500,2500⟩) && !(terminal (put testA 11 ⟨-2501,2500⟩)) &&
  check t == 0 && visit (put start 1 ⟨0,0⟩) t == 1

def probe (v : Box) : Nat → Nat
  | 0 => 0
  | k+1 =>
    match contract v 5 with
    | none => 1
    | some w =>
      if terminal w then 1 else
        let i := widest w
        let m := middle (w.get i)
        1 + probe (left w i m) k + probe (right w i m) k

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", depth] =>
    let fuel := depth.toNat?.getD 0
    let n := check fuel
    IO.println s!"fuel {fuel}, nodes {n}"
    if n == 0 then return 1 else return 0
  | ["test", depth] =>
    let d := depth.toNat?.getD 0
    if !(controls (min 1 d)) then
      IO.eprintln "A control failed"
      return 1
    IO.println s!"Controls passed. Nodes in the first {d} levels: {probe start d}"
    return 0
  | _ =>
    IO.eprintln "Use 'test 12' for controls or 'check 121' for the full run."
    return 2
