import Std

namespace CutProfiles

-- At each cap endpoint count the remaining arm length. The final
-- constructor means a parallel edge closing a two-cycle with the cap.
inductive State where
  | empty | left1 | left2 | right1 | right2 | both | parallel
  deriving BEq, DecidableEq, Repr

open State

def arms : State → Nat × Nat
  | empty => (0, 0)
  | left1 => (1, 0)
  | left2 => (2, 0)
  | right1 => (0, 1)
  | right2 => (0, 2)
  | _ => (1, 1)

def compatible (x y : State) : Bool :=
  if x == parallel then y == empty
  else if y == parallel then x == empty
  else (arms x).1 + (arms y).1 ≤ 2 && (arms x).2 + (arms y).2 ≤ 2

-- Generate every multiset of five states in this order.
def multisets : Nat → List State → List (List State)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs =>
    ((multisets n (x::xs)).map (x :: ·)) ++ multisets (n+1) xs

def profiles := (multisets 5 [empty,left1,left2,right1,right2,both,parallel]).filter
  (fun p => (p.countP (fun x => (arms x).1 > 0)) ≤ 2 &&
            (p.countP (fun x => (arms x).2 > 0)) ≤ 2)

-- Choose the image of each color once by removing it from the unused list.
def fits : List State → List State → Bool
  | [], ys => ys.isEmpty
  | x::xs, ys => ys.any fun y => compatible x y && fits xs (ys.erase y)

def badDirection (p q : List State) : Bool :=
  let exclusive := p.count empty == 1 && p.count both + p.count parallel == 0
  let shared := q.count both + q.count parallel == 2
  exclusive && shared &&
    (p.count left1 + p.count right1 == 0 || q.count parallel == 2)

theorem classification : profiles.all (fun p => profiles.all fun q =>
    fits p q == !(badDirection p q || badDirection q p)) = true := by
  native_decide

theorem counts : profiles.length = 57 ∧
    ((profiles.flatMap fun p => profiles.map fun q => fits p q).count false) = 22 := by
  native_decide

#print axioms classification
end CutProfiles
