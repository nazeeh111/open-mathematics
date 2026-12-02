import Std
namespace Adam.DegreeThree

-- Use 0,1,2 for a,b,c in directed cyclic order.
def arc (u v : Nat) : Bool := (u+1)%3 == v

def directed (w : List Nat) := (w.zip w.tail).all fun (u,v) => arc u v

def extend (remaining : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => remaining.flatMap fun u => (extend (remaining.erase u) n).map (u :: ·)

def words := (List.range 4).flatMap (extend [0,1,2])

def prefixes := words.filter fun w => directed w && w.getLast? == some 0

def follows (tb tc : Bool) (s : List Nat) : Bool :=
  directed s && ((s.head? == some 1 && tb) || (s.head? == some 2 && tc))

def positive (tb tc : Bool) := (prefixes.flatMap fun p =>
  words.filter fun s => follows tb tc s && decide (p ++ s).Nodup).length

theorem one_run (tb tc : Bool) :
    (positive tb tc : Int) - prefixes.length =
      (if tb then 3 else 0) + (if tc then 1 else 0) - 3 := by
  cases tb <;> cases tc <;> decide

-- The matched path ends with the second exterior run. Its four nonempty
-- blocks alternate between the triangle and the exterior.
structure Target (V : Type) where
  initial : List Nat
  first : List V
  middle : List Nat
  last : List V

variable {V : Type}

def successor (a : Fin 3) : Fin 3 := ⟨(a.val+1)%3, Nat.mod_lt _ (by decide)⟩
def previous (a : Fin 3) : Fin 3 := ⟨(a.val+2)%3, Nat.mod_lt _ (by decide)⟩

def miss (a : Fin 3) (p : List V) (q : V) : Target V :=
  ⟨[(previous a).val,a.val], p, [(successor a).val], [q]⟩

def enter (a : Fin 3) (r h : List V) : Target V :=
  ⟨[(previous a).val,a.val], r, [(successor a).val], h⟩

def initialBlock (a : Fin 3) (s : V) (tail : List V) : Target V :=
  ⟨[(successor a).val], tail, [(previous a).val,a.val], [s]⟩

-- Decode the original pair (last triangle vertex, entire exterior path).
def recover (t : Target V) : Option (Nat × List V) :=
  match t.initial, t.middle with
  | [_,a], [_] => some (a, if t.last.length == 1 then t.first else t.first ++ t.last)
  | [_], [_,a] => some (a,t.last ++ t.first)
  | _,_ => none

theorem miss_recovers (a : Fin 3) (p : List V) (q : V) :
    recover (miss a p q) = some (a.val,p) := rfl

theorem enter_recovers (a : Fin 3) (r h : List V) (long : 2 ≤ h.length) :
    recover (enter a r h) = some (a.val,r++h) := by
  have hn : h.length ≠ 1 := by omega
  simp [recover, enter, hn]

theorem initial_recovers (a : Fin 3) (s : V) (tail : List V) :
    recover (initialBlock a s tail) = some (a.val,s::tail) := rfl

#print axioms one_run
#print axioms miss_recovers
#print axioms enter_recovers
#print axioms initial_recovers
end Adam.DegreeThree
