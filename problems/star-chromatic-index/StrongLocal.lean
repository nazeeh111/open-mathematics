import Std

/-! Explicit tree witness for one-edit restoration of a cubic vertex. -/
namespace StrongLocal

abbrev Edge := Nat × Nat
abbrev Color := Fin 6

def exterior : List Edge :=
  [(0,1),(0,2),(1,4),(2,6), (10,11),(10,12),(11,14),(12,16),
   (20,21),(20,22),(21,23),(21,24),(22,25),(22,26)]
def initial : List Color := [0,1,3,3,0,1,3,3,2,4,3,5,3,5]
def roots : List Nat := [0,10,20]
def joined := exterior ++ roots.map (fun r => (r,30))

def out (es : List Edge) (v : Nat) : List (Nat × Nat) :=
  es.zipIdx.filterMap fun ((a,b),i) =>
    if a == v then some (b,i) else if b == v then some (a,i) else none

/-- Edge index sequences along nonbacktracking walks. On these trees
every such walk is a simple path. -/
def walks (es : List Edge) (prev v : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => ((out es v).filter (fun t => t.1 != prev)).flatMap fun (w,i) =>
      (walks es v w n).map (i :: ·)

def paths (es : List Edge) (n : Nat) : List (List Nat) :=
  (List.range 31).flatMap fun v => walks es 31 v n

def distinctAt (w : List Color) (i j : Nat) : Bool := w[i]? != w[j]?

def proper (es : List Edge) (w : List Color) : Bool :=
  w.length == es.length && (paths es 2).all (fun
    | [i,j] => distinctAt w i j
    | _ => false)

def strong (es : List Edge) (w : List Color) : Bool :=
  proper es w && (paths es 3).all (fun
    | [i,_,k] => distinctAt w i k
    | _ => false)

def star (es : List Edge) (w : List Color) : Bool :=
  proper es w && (paths es 4).all (fun
    | [i,j,k,l] => distinctAt w i k || distinctAt w j l
    | _ => false)

theorem old_strong : strong exterior initial := by decide +kernel

/-- For any terminal and any name avoiding its two flanks, its pendant is legal. -/
theorem individual : roots.all (fun r =>
    (List.finRange 6).all (fun c =>
      ((out exterior r).any (fun t => initial[t.2]? == some c)) ||
       star (exterior ++ [(r,30)]) (initial ++ [c]))) = true := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem unchanged_fails (p q r : Color) :
    star joined (initial ++ [p,q,r]) = false := by
  have h : ∀ a b c : Color, star joined (initial ++ [a,b,c]) = false := by decide +kernel
  exact h p q r

theorem one_edit_works :
    star joined (initial.set 0 2 ++ [0,5,1]) := by decide +kernel

#print axioms old_strong
#print axioms individual
#print axioms unchanged_fails
#print axioms one_edit_works
end StrongLocal
