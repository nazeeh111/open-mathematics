import Std

/-!
Executable interval calculation for the ordered GTZ chart. Integer intervals
for minors and their squares use denominators N and N² respectively.
The verifier returns no certificate at an unresolved leaf. The connection
between its result and the real-valued covering statement is proved separately.
-/

namespace GTZ

inductive Shape
  | a
  | brow (i j : Fin 3)
  | bcol (i j : Fin 3)
  | c (i j : Fin 3)

namespace Shape

def active (s : Shape) (t : Fin 20) : Bool :=
  let r : Fin 3 := ⟨(t.val%10-1)/3%3, Nat.mod_lt _ (by decide)⟩
  let k : Fin 3 := ⟨(t.val%10-1)%3, Nat.mod_lt _ (by decide)⟩
  if t.val = 0 then true else if t.val = 10 then false else
  match s with
  | .a => decide (t.val < 10)
  | .brow i j => if t.val < 10 then decide (r = i ∨ k ≠ j)
    else decide (r ≠ i ∧ k ≠ j)
  | .bcol i j => if t.val < 10 then decide (k = j ∨ r ≠ i)
    else decide (r ≠ i ∧ k ≠ j)
  | .c i j => if t.val < 10 then decide (r ≠ i ∨ k ≠ j)
    else decide (r ≠ i ∧ k ≠ j)

def all : List Shape :=
  .a :: (List.finRange 3).flatMap fun i =>
    (List.finRange 3).flatMap fun j => [.brow i j, .bcol i j, .c i j]

end Shape

namespace Grid
abbrev Ix := Fin 20
def N : Int := 1000000
def flip (t : Ix) : Ix := ⟨(t.val+10)%20, Nat.mod_lt _ (by decide)⟩

structure Span where
  lo : Int
  hi : Int
  deriving BEq, Repr

namespace Span

@[inline] def inter (x y : Span) : Span := ⟨max x.lo y.lo, min x.hi y.hi⟩

@[inline] def prod (x y : Span) : Span :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩

@[inline] def sq (x : Span) : Span :=
  let l := max 0 (max x.lo (-x.hi))
  let h := max x.hi (-x.lo)
  ⟨l*l, h*h⟩

@[inline] def add (x y : Span) : Span := ⟨x.lo+y.lo, x.hi+y.hi⟩
@[inline] def sub (x y : Span) : Span := ⟨x.lo-y.hi, x.hi-y.lo⟩
@[inline] def scaleDown (x : Span) : Span := ⟨x.lo / N, -((-x.hi) / N)⟩

end Span

abbrev Box := Vector Span 20
def labels : List Ix := List.finRange 20

@[inline] def put (v : Box) (i : Ix) (x : Span) : Box := v.set i.val x i.isLt
@[inline] def clip (v : Box) (i : Ix) (x : Span) : Box := put v i ((v.get i).inter x)

def ordered (v : Box) (i j : Ix) : Box :=
  let x := v.get i
  let y := v.get j
  put (put v i ⟨max x.lo y.lo,x.hi⟩) j ⟨y.lo,min y.hi x.hi⟩

def dom (v : Box) (i : Ix) : Box :=
  let x := v.get 1
  let y := v.get i
  clip (clip v 1 ⟨max y.lo (-y.hi),x.hi⟩) i ⟨-x.hi,x.hi⟩

def arrange (p : Box) : Box :=
  let v := ordered (ordered (ordered (ordered p 2 3) 4 7) 2 4) 1 2
  dom (dom (dom (dom v 5) 6) 8) 9

@[inline] def cof (v : Box) (t a b c d : Ix) : Box :=
  let x := (v.get a).prod (v.get b)
  let y := (v.get c).prod (v.get d)
  clip v t (x.sub y).scaleDown

@[inline] def expand (v : Box) (a b c : Ix) : Box :=
  let f := fun i => (v.get i).prod (v.get (flip i))
  clip v 10 (((f a).add (f b)).add (f c)).scaleDown

def algebra (p : Box) : Box :=
  let v := arrange p
  let v := cof v 11 5 9 6 8
  let v := cof v 12 6 7 4 9
  let v := cof v 13 4 8 5 7
  let v := cof v 14 3 8 2 9
  let v := cof v 15 1 9 3 7
  let v := cof v 16 2 7 1 8
  let v := cof v 17 2 6 3 5
  let v := cof v 18 3 4 1 6
  let v := cof v 19 1 5 2 4
  expand (expand (expand v 1 2 3) 4 5 6) 7 8 9

def coherent (v : Box) : Bool := labels.all fun i => decide ((v.get i).lo ≤ (v.get i).hi)

/-- This integer table is checked against all the labelled row exchanges. -/
def neighbors : Vector (List Ix) 20 := #v[
  [1,2,3,4,5,6,7,8,9],
  [0,2,3,4,19,18,7,16,15],
  [1,0,3,19,5,17,16,8,14],
  [1,2,0,18,17,6,15,14,9],
  [1,19,18,0,5,6,7,13,12],
  [19,2,17,4,0,6,13,8,11],
  [18,17,3,4,5,0,12,11,9],
  [1,16,15,4,13,12,0,8,9],
  [16,2,14,13,5,11,7,0,9],
  [15,14,3,12,11,6,7,8,0],
  [11,14,17,12,15,18,13,16,19],
  [10,14,17,12,9,6,13,8,5],
  [11,9,6,10,15,18,13,7,4],
  [11,8,5,12,7,4,10,16,19],
  [11,10,17,9,15,3,8,16,2],
  [9,14,3,12,10,18,7,16,1],
  [8,14,2,7,15,1,13,10,19],
  [11,14,10,6,3,18,5,2,19],
  [6,3,17,12,15,10,4,1,19],
  [5,2,17,4,1,18,13,16,10]]

def ns (i : Ix) := neighbors.get i

@[inline] def sumEnds (v : Box) (i : Ix) (f : Span → Int) : Int :=
  (ns i).foldl (fun x k => x + f (v.get k)) 0

def sweep (v : Box) (js : List Ix) (f : Ix → Span) : Box :=
  js.foldl (fun w j => clip w j (f j)) v

@[inline] def up (x d : Int) : Int := -((-x) / d)

def adjust (q : Box) (i : Ix) (d : Int) : Box :=
  let l := up d 25
  let h := up d 5
  let w := if l < N*N then
      sweep q (ns i) fun j => ⟨(q.get j).hi - l, (q.get j).hi⟩
    else q
  if h < N*N then
    sweep w (ns (flip i)) fun j => ⟨(q.get j).lo, (q.get j).lo + h⟩
  else w

def cut (q : Box) (i : Ix) : Option Box :=
  let c := flip i
  let a := sumEnds q i Span.hi
  let b := sumEnds q c Span.lo
  let h := sumEnds q c Span.hi
  let x := (q.get i).lo
  let u := 25*a - 5*b + (q.get c).hi
  let v := min (5*a) (2*h)
  let r : Span := ⟨x, max (up (max 0 u) 125) (up v 50)⟩
  if v < 50*x then
    let d := u - 125*x
    if d < 0 then none else some (clip (adjust q i d) i r)
  else some (clip q i r)

def cuts (q : Box) : List Ix → Option Box
  | [] => some q
  | i :: js => match cut q i with
    | none => none
    | some w => cuts w js

/-- Root candidates are used only after their squares pass a direct check. -/
def newton (n : Int) (x : Int) : Nat → Int
  | 0 => x
  | k+1 =>
    let y := (x+n/x)/2
    if x ≤ y then x else newton n y k

def root (n : Int) : Int := if n ≤ 1 then n else newton n N 26

def trimHi (x : Span) (q : Int) : Span :=
  let h := if q = 0 then 0 else root (q-1) + 1
  if 0 ≤ h ∧ q ≤ h*h then x.inter ⟨-h,h⟩ else x

def trimLo (x : Span) (q : Int) : Span :=
  let l := root q
  if l*l ≤ q then
    ⟨if -l < x.lo then max x.lo l else x.lo, if x.hi < l then min x.hi (-l) else x.hi⟩
  else x

def lift (x y : Span) : Span :=
  let old := x.sq
  let w := if y.hi < old.hi then trimHi x y.hi else x
  if old.lo < y.lo then trimLo w y.lo else w

def liftBox (v q : Box) : Box :=
  Vector.ofFn fun i => if i = 0 then v.get i else lift (v.get i) (q.get i)

def contract (p : Box) : Nat → Option Box
  | 0 => some p
  | k+1 =>
    let v := algebra p
    if coherent v then
      match cuts (v.map Span.sq) labels with
      | none => none
      | some q =>
        let w := liftBox v q
        if coherent w then
          if w == v then some w else contract w k
        else none
    else none

def large (x : Span) : Bool := decide (600000 < x.lo ∨ x.hi < -600000)
def small (x : Span) : Bool := decide (-2500 ≤ x.lo ∧ x.hi ≤ 2500)
def accepts (v : Box) (s : Shape) : Bool := labels.all fun i =>
  if s.active i then large (v.get i) else small (v.get i)
def terminal (v : Box) : Bool :=
  (labels.all fun i => large (v.get i) || small (v.get i)) && Shape.all.any (accepts v)

def priority (x : Span) : Int :=
  let q := x.sq
  8*(q.hi-q.lo) + 5*N*(x.hi-x.lo)

def widest (v : Box) : Ix :=
  [2,3,4,5,6,7,8,9].foldl (fun i j =>
    if priority (v.get i) < priority (v.get j) then j else i) 1

def middle (x : Span) : Int :=
  let m := (x.lo+x.hi).tdiv 2
  if x.lo < -100000 ∧ 100000 < x.hi ∧ -200000 < m ∧ m < 200000 then 0 else m

def left (v : Box) (i : Ix) (m : Int) : Box := put v i ⟨(v.get i).lo,m⟩
def right (v : Box) (i : Ix) (m : Int) : Box := put v i ⟨m,(v.get i).hi⟩

/-- A zero count records an unresolved box. A positive count is the number
of nodes in a successful verification. Depth zero cannot split. -/
def visit (p : Box) : Nat → Nat
  | 0 => 0
  | k+1 =>
    match contract p 5 with
    | none => 1
    | some v =>
      if terminal v then 1 else
        let i := widest v
        let x := v.get i
        if x.hi - x.lo < 2 then 0 else
          let m := middle x
          let a := visit (left v i m) k
          if a = 0 then 0 else
            let b := visit (right v i m) k
            if b = 0 then 0 else 1+a+b

def start : Box := Vector.ofFn fun i =>
  if i = 0 then ⟨N,N⟩ else if i = 1 then ⟨740000,N⟩
  else if i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 then ⟨0,N⟩ else ⟨-N,N⟩

def check (fuel : Nat) : Nat := visit start fuel

end Grid
end GTZ
