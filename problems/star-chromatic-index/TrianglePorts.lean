import Std

namespace TrianglePorts

abbrev Set5 := List Nat
def old : Set5 := [0,1,2,3,4]
def ids : List Nat := [0,1,2]
def subsets (l : Set5) : List Set5 := match l with
  | [] => [[]]
  | x::xs => let ss := subsets xs; ss ++ ss.map (x :: ·)

def shapes (i : Nat) := (subsets old).filter fun s => s.length ≤ 2 && !s.contains i
def triples {α : Type} (a b c : List α) :=
  a.flatMap fun x => b.flatMap fun y => c.map fun z => [x,y,z]
def opp (k : Nat) := ((k+1)%3,(k+2)%3)
def shared (f : List Set5) (k : Nat) :=
  let (i,j) := opp k
  old.filter fun c => f[i]!.contains c && f[j]!.contains c

def fresh (f : List Set5) := (triples old old old).any fun h =>
  ids.all fun k => let (i,j) := opp k
                   h[k]! != h[i]! && !(f[i]!.contains h[k]! || f[j]!.contains h[k]!)

def usable (f l : List Set5) := ids.any fun k =>
  let (i,j) := opp k
  old.any fun h =>
    !(f[i]!.contains h || f[j]!.contains h) &&
    (old.countP fun c =>
      let active := c ≥ 3 && f[k]!.contains c &&
        (!(l[i]!.contains c) || f[j]!.contains k) &&
        (!(l[j]!.contains c) || f[i]!.contains k)
      c != k && c != h && !l[k]!.contains c &&
        !(if h == k then f[k]!.contains c else active)) ≥ 2

def check (f : List Set5) := fresh f ||
  (triples (subsets (shared f 0)) (subsets (shared f 1)) (subsets (shared f 2))).all
    fun l => !(ids.all fun k =>
                  let (i,j) := opp k
                  !(l[i]!.any fun c => l[j]!.contains c)) || usable f l

theorem boundary : (triples (shapes 0) (shapes 1) (shapes 2)).all check = true := by
  native_decide

#print axioms boundary
end TrianglePorts
