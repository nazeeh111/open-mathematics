import Std
namespace DenseCube

def edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]
def six := [4,5,2,2,5,3,0,1,1,3,0,4]
def five := [4,1,2,2,3,3,0,1,1,3,0,4]
def four := [0,1,2,2,3,3,0,1,1,3,0,2]

def out (w : List Nat) (u : Nat) : List (Nat × Nat) :=
  (edges.zip w).filterMap fun ((a,b),c) =>
    if a == u then some (b,c) else if b == u then some (a,c) else none

def walks (w : List Nat) (prev u : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => ((out w u).filter (fun t => t.1 != prev)).flatMap fun (v,c) =>
      (walks w u v n).map (c :: ·)

def star (w : List Nat) : Bool :=
  (List.range 8).all fun u =>
    decide (((out w u).map Prod.snd).Nodup) &&
    (walks w 8 u 4).all (fun s => match s with
      | [a,b,c,d] => a != c || b != d
      | _ => false)

def dense : Bool := (List.range 8).all fun u =>
  (out six u).all fun (v,_) =>
    (List.range 6).all fun c => (walks six v u 3).any (fun s => s.contains c)

def cost (a b : List Nat) := ((a.zip b).filter (fun t => t.1 != t.2)).length

theorem certificate : star six ∧ star five ∧ star four ∧ dense ∧
    ((List.range 6).all fun c => six.count c == 2) ∧
    cost six five = 2 ∧ cost six four = 4 := by decide +kernel

#print axioms certificate
end DenseCube
