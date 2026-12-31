import Std

/-!
Finite move lower bounds for one star opposite one cell.

A cell is a bit mask. Bits 0 through 6 denote p,a,b,c,x,d,q.
Each three-face is the mask of its three labels. A mesh is a
list of distinct four-element subsets. Geometry enters only
via the four forbidden moves and, for the four-move case, two
pairs of crossing edges. The paper justifies these restrictions.
-/

namespace SeamLower

abbrev Mesh := List Nat
def labels : List Nat := [1,2,4,8,16,32,64]
def p := 1
def a := 2
def b := 4
def c := 8
def x := 16
def d := 32
def q := 64

def initial : Mesh :=
  [p+x+a+b, p+x+b+c, p+x+c+d, p+x+d+a, q+p+a+b]

def holds (s t : Nat) : Bool := (s &&& t) == s
def size (t : Nat) := (labels.filter (fun u => holds u t)).length
def adjacent (s t : Nat) : Bool := size (s &&& t) == 3

def validMesh (m : Mesh) : Bool :=
  decide m.Nodup && m.all (fun v => v < 128 && size v == 4)

/-- Every n-entry sublist, preserving the original order. -/
def choose : Nat → Mesh → List Mesh
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, v::vs => ((choose k vs).map (v :: ·)) ++ choose (k+1) vs

def banned (old new : Nat) : Bool :=
  (old == p+x+a && new == b+d) || (old == p+x+c && new == b+d) ||
  (old == p+x+d && new == a+c) || (old == p+x+a && new == q+d)

def hasEdge (m : Mesh) (e : Nat) := m.any (holds e)
def ties (m : Mesh) : Bool :=
  (hasEdge m (q+x) && hasEdge m (a+c)) ||
  (hasEdge m (q+d) && hasEdge m (p+x))

/-- Complement the old group within all four-subsets of the same five sites.
    The move can go either way. -/
def step (tied : Bool) (m group : Mesh) : Option Mesh := do
  let span := group.foldl (· ||| ·) 0
  if size span != 5 then failure
  let old := group.foldl (· &&& ·) span
  let new := span - old
  if banned old new then failure
  let rest := m.filter (fun t => !group.contains t)
  if rest.any (fun t => holds old t || holds new t) then failure
  let fresh := (labels.filter (fun u => holds u old)).map (span - ·)
  let out := rest ++ fresh
  if tied && ties out then failure
  return out

def next (tied : Bool) (m : Mesh) : List Mesh :=
  (choose 2 m ++ choose 3 m).filterMap (step tied m)

/-- A traversal from the current cell to the owner of the indicated
    right contact, visiting exactly the still unused cells. -/
def finish (face : Nat) : Nat → Nat → Mesh → Bool
  | 0, _, _ => false
  | k+1, cur, unused =>
    if holds face cur then unused.isEmpty else
    unused.any (fun t => adjacent cur t && finish face k t (unused.erase t))

def second (face : Nat) (unused : Mesh) : Bool :=
  unused.any (fun t => holds (p+d+a) t && finish face unused.length t (unused.erase t))

/-- The first path starts at the owner of pbc and stops on either
    right contact. It cannot use the owner of pda. -/
def first : Nat → Nat → Mesh → Bool
  | 0, _, _ => false
  | k+1, cur, unused =>
    if holds (p+d+a) cur then false
    else if holds (q+p+b) cur then second (q+a+b) unused
    else if holds (q+a+b) cur then second (q+p+b) unused
    else unused.any (fun t => adjacent cur t && first k t (unused.erase t))

def joins (m : Mesh) : Bool :=
  m.any (fun t => holds (p+b+c) t && first m.length t (m.erase t))

def separated (m : Mesh) : Bool :=
  validMesh m &&
  [p+b+c, p+d+a, q+p+b, q+a+b].all
    (fun f => (m.filter (holds f)).length == 1) &&
  !joins m

def check (tied : Bool) : Nat → Mesh → Bool
  | 0, m => separated m
  | k+1, m => separated m && (next tied m).all (check tied k)

/-- Membership in the formal search tree, allowing earlier stopping. -/
inductive Reached (tied : Bool) : Nat → Mesh → Mesh → Prop where
  | stop (k m) : Reached tied k m m
  | more {k m h z} : h ∈ next tied m → Reached tied k h z → Reached tied (k+1) m z

theorem noJoin {tied k m z} (r : Reached tied k m z)
    (ok : check tied k m = true) : joins z = false := by
  induction r with
  | stop n M =>
    have h : separated M = true := by
      cases n with
      | zero => exact ok
      | succ n => exact (Bool.and_eq_true_iff.mp ok).1
    have e := (Bool.and_eq_true_iff.mp h).2
    cases z : joins M with
    | false => rfl
    | true => rw [z] at e; contradiction
  | more e _ ih =>
    exact ih ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2) _ e)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem unjoined_two : check false 2 initial = true := by decide +kernel
theorem unjoined_three : check true 3 initial = true := by decide +kernel

theorem no_shortcut {m} (r : Reached false 2 initial m) :
    joins m = false := noJoin r unjoined_two

theorem double_tie {m} (r : Reached true 3 initial m) :
    joins m = false := noJoin r unjoined_three

/-- Positive controls for each of the three costs. -/
theorem controls :
    joins [p+b+c+d, x+b+c+d, p+x+b+d, p+q+b+x, p+x+d+a, p+q+a+x, q+a+b+x] = true ∧
    joins [p+b+c+q, p+x+d+a, p+q+a+x, p+q+d+x, p+q+d+c, q+d+c+x, q+b+c+x, q+a+b+x] = true ∧
    joins [p+b+c+q, p+a+d+q, p+c+d+q, a+c+d+q, a+c+d+x, a+b+c+x, a+b+c+q] = true := by
  decide +kernel

#print axioms unjoined_two
#print axioms unjoined_three
#print axioms no_shortcut
#print axioms double_tie
#print axioms controls

end SeamLower
