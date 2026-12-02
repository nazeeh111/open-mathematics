import Std
namespace Adam.ModuleSeven

def arc (flipped : Bool) (i j : Nat) : Bool :=
  if flipped && ((i == 0 && j == 1) || (i == 1 && j == 0)) then i == 1
  else [1, 2, 4].contains ((j + 7 - i) % 7)

def words (available : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s+1 => available.flatMap fun i =>
      (words (available.erase i) s).map (i :: ·)

-- A cut always starts a new path. A join requires an arc.
def splits (f : Bool) : List Nat → Nat → Nat
  | [], k => if k == 0 then 1 else 0
  | [_], k => if k == 1 then 1 else 0
  | _ :: _ :: _, 0 => 0
  | a :: b :: tail, k+1 =>
      splits f (b :: tail) k + (if arc f a b then splits f (b :: tail) (k+1) else 0)

def profile (f : Bool) (s k : Nat) := ((words (List.range 7) s).map
  (fun w => splits f w k)).sum

def isCycle (f : Bool) : List Nat → Bool
  | a :: b :: c :: tail =>
    let rest := b :: c :: tail
    rest.all (a < ·) && ((a :: rest).zip rest).all (fun p => arc f p.1 p.2) &&
      arc f (rest.getLast (by simp [rest])) a
  | _ => false

def cycles (f : Bool) (s : Nat) :=
  ((words (List.range 7) s).filter (isCycle f)).length

theorem profileWeak : (List.range 8).all (fun s =>
    (List.range (s+1)).all (fun k => profile true s k ≤ profile false s k)) = true := by
  native_decide

theorem cycleWeak : (List.range 8).all (fun s => cycles true s ≤ cycles false s) = true := by
  native_decide

theorem strictTriangles : cycles true 3 < cycles false 3 := by decide

#print axioms profileWeak
#print axioms cycleWeak
#print axioms strictTriangles
end Adam.ModuleSeven
