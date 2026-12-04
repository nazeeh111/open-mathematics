import Std

namespace FourSpoke

abbrev Cell := List Nat

/-- Labels 0..3 form the rim. Rotation and reversal present its two directions. -/
def rim (offset : Fin 4) (reverse : Bool) (j : Nat) : Nat :=
  (offset.val + if reverse then 4 - j % 4 else j % 4) % 4

def canonical (labels : List Nat) : Cell :=
  [0,1,2,3,4,5].filter (fun x => labels.contains x)

/-- Index 0 is the strict 2-to-3 flip, 1 its boundary 2-to-2 version,
and 2 the axial 4-to-4 replacement. The port pole can have either label. -/
def cells (mode : Fin 3) (offset : Fin 4) (rev swap : Bool) : List Cell :=
  let r := rim offset rev
  let u := if swap then 5 else 4
  let a := if swap then 4 else 5
  let retained := [[u,a,r 1,r 2], [u,a,r 2,r 3]]
  let common := [[r 1,r 3,u,a], [r 1,r 3,u,r 0]]
  let labels :=
    if mode.val = 0 then retained ++ common ++ [[r 1,r 3,a,r 0]]
    else if mode.val = 1 then retained ++ common
    else [[r 0,r 2,u,r 3],[r 0,r 2,u,r 1],[r 0,r 2,a,r 3],[r 0,r 2,a,r 1]]
  labels.map canonical

def port (offset : Fin 4) (rev swap : Bool) (j : Nat) : Cell :=
  canonical [if swap then 5 else 4, rim offset rev j, rim offset rev (j+1)]

def order (m : Fin 3) (j : Fin 4) : List Nat :=
  match m.val, j.val with
  | 0, 0 => [3,4,2,0,1]
  | 0, 1 => [0,1,2,4,3]
  | 0, 2 => [1,0,2,4,3]
  | 0, _ => [3,4,2,1,0]
  | 1, 0 => [3,2,0,1]
  | 1, 1 => [0,1,2,3]
  | 1, 2 => [1,0,2,3]
  | 1, _ => [3,2,1,0]
  | _, 0 | _, 1 => [1,3,2,0]
  | _, _ => [0,2,3,1]

def witness (m : Fin 3) (i : Fin 4) (rev swap : Bool) (j : Fin 4) :=
  (order m j).map ((cells m i rev swap).getD · [])

def owners (w : List Cell) (f : Cell) := w.filter (fun t => f.all t.contains)

def shared (t s : Cell) := (t.filter s.contains).length

/-- A permutation of all distinct four-vertex cells, consecutive triangular
contacts, and unique owners of the prescribed opposite port faces at both ends. -/
theorem opposite_ports : ∀ (m : Fin 3) (i j : Fin 4) (rev swap : Bool),
    let t := cells m i rev swap
    let w := witness m i rev swap j
    w.Perm t ∧ w.Nodup ∧ w.length = (if m.val = 0 then 5 else 4) ∧
    (∀ c ∈ w, c.length = 4) ∧
    (∀ e ∈ w.zip w.tail!, shared e.1 e.2 = 3) ∧
    owners w (port i rev swap j.val) = [w.head!] ∧
    owners w (port i rev swap (j.val+2)) = [w.getLast!] := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 0 in
  decide +kernel

#print axioms opposite_ports

end FourSpoke
