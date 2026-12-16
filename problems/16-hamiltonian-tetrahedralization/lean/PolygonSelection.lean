import Std

/-!
Switches at the boundary of a triangulated polygon.

A rooted polygon is represented by its ordered binary decomposition. A leaf
is one boundary side. The charge constraints are tracked at the
two exposed corners. `complete` proves that every legal last join has a
marking in the local grammar below. All constants in the finite invariant
are checked by kernel reduction. The passage between this grammar and
planar regions, and the spatial construction, are separate written proofs.
-/

namespace PolygonSelection
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

/-- Edge label 0 is free. Labels 1 and 2 charge the left or right end. -/
def edges : List Nat := [0, 1, 2]

/-- The initial histories are N, A, R with no charges, B with no charges.
R has three histories 2,3,4 and B two histories 5,6. The value 7 is invalid. -/
def kinds : List Nat := [0, 1, 2, 5]

def price (x : Nat) : Nat := if x == 1 || 5 ≤ x then 1 else 0

def advance (x : Nat) (pay outer : Bool) : Nat :=
  if x == 0 then if pay then 7 else 0
  else if x == 1 then if pay && !outer then 7 else 1
  else if x ≥ 5 then if pay then x+1 else x
  else if pay then if x == 4 then 7 else x+1
  else if x == 2 then 2 else 4

def together (z w : Nat) : Bool :=
  if z ≥ 5 || w ≥ 5 then z ≥ 5 && w ≥ 5 && z+w ≤ 11
  else if z < 2 || w < 2 then z == w
  else z == 2 || w == 2 || (z == 3 && w == 3)

structure Ends where
  x : Nat
  y : Nat
  deriving DecidableEq, BEq

def update (x y e : Nat) (outer : Bool) : Ends :=
  ⟨advance x (e == 1) outer, advance y (e == 2) outer⟩

def legal (s : Ends) : Bool := s.x < 7 && s.y < 7

/-- End colors, a bound on the number of weak selected vertices in the
active component, and rank 1 (pending), 2 (settled), or 3 (offering). -/
structure State where
  x : Bool
  y : Bool
  cost : Nat
  rank : Nat
  deriving Repr, DecidableEq

def covers (t s : State) : Bool :=
  t.x == s.x && t.y == s.y && t.cost ≤ s.cost && t.rank ≥ s.rank

def initial (x y e : Nat) : List State :=
  let first : State := ⟨false, false, 0, if e == 0 then 3 else 2⟩
  [first] ++
    (if x == 0 then [] else [⟨true, false, price x, 2⟩]) ++
    (if y == 0 then [] else [⟨false, true, price y, 2⟩]) ++
    (if x == 0 || y == 0 || price x + price y > 1 then []
     else [⟨true, true, price x + price y, 2⟩])

/-- All selected vertices in the new triangle meet one another. Count
the shared vertex only once, then forget any component that closes. -/
def combine (z e : Nat) (a b : State) : List State :=
  let d := a.cost + b.cost - (if a.y then price z else 0)
  let seed := a.x != a.y || b.x != b.y || a.rank == 3 || b.rank == 3
  if a.y != b.x || d > 1 || (!seed && e != 0) then []
  else
    let rank := if a.x != b.y || e != 0 then 2 else if seed then 3 else 1
    [⟨a.x, b.y, if a.x || b.y then d else 0, rank⟩]

def finalOK (e : Nat) (s : State) : Bool :=
  s.rank ≥ 2 || (e == 0 && !s.x && !s.y)

/-- A tree carries the seam label, but no preassigned vertex colors. -/
inductive Tree where
  | side (x y e : Nat)
  | fork (a b : Tree) (e : Nat)

/-- Legal boundary histories on proper subpolygons. -/
inductive Admissible : Tree → Ends → Prop where
  | side {x y e} : x ∈ kinds → y ∈ kinds → e ∈ edges →
      legal (update x y e true) → Admissible (.side x y e) (update x y e true)
  | fork {a b l r e} : Admissible a l → Admissible b r → e ∈ edges →
      together l.y r.x → legal (update l.x r.y e false) →
      Admissible (.fork a b e) (update l.x r.y e false)

/-- Constructive grammar for a coloring of the tree. A stronger state
can be used in place of a weaker promise at either kind of node. -/
inductive Marked : Tree → Ends → State → Prop where
  | side {x y e t s} : t ∈ initial x y e → covers t s →
      Marked (.side x y e) (update x y e true) s
  | fork {a b l r u v e t s} : Marked a l u → Marked b r v →
      together l.y r.x → t ∈ combine l.y e u v → covers t s →
      Marked (.fork a b e) (update l.x r.y e false) s

structure Row where
  ends : Ends
  states : List State

/-- The input credits are two minus the cost, with zero denoting
absence. A stronger promise with the same cost subsumes a weaker one. -/
def row (x y a b c u v w : Nat) : Row :=
  ⟨⟨x,y⟩,
    (if a == 0 then [] else [⟨true,false,2-a,2⟩]) ++
    (if b == 0 then [] else [⟨false,true,2-b,2⟩]) ++
    (if c == 0 then [] else [⟨false,false,0,c⟩]) ++
    (if u > v then [⟨true,true,2-u,1⟩] else []) ++
    (if v > w then [⟨true,true,2-v,2⟩] else []) ++
    (if w > 0 then [⟨true,true,2-w,3⟩] else [])⟩

def extendable (table : List Row) (p : Ends) (out : List State) : Bool :=
  table.any fun q => decide (q.ends = p) &&
    q.states.all fun s => out.any fun t => covers t s

def outputs (l r : Row) (e : Nat) : List State :=
  l.states.flatMap fun u => r.states.flatMap fun v => combine l.ends.y e u v

def test (table : List Row) (l r : Row) (e : Nat) : Bool :=
  let inner := update l.ends.x r.ends.y e false
  let top := update l.ends.x r.ends.y e true
  let out := outputs l r e
  (!legal inner || extendable table inner out) &&
    (!legal top || out.any (finalOK e))

def checkRow (table : List Row) (l : Row) : Bool :=
  table.all fun r => !together l.ends.y r.ends.x || edges.all (test table l r)

def checkBase (table : List Row) : Bool :=
  kinds.all fun x => kinds.all fun y => edges.all fun e =>
    let d := update x y e true
    !legal d || extendable table d (initial x y e)

theorem unpack {table : List Row} {p : Ends} {out : List State} (h : extendable table p out) :
    ∃ q ∈ table, q.ends = p ∧ ∀ s ∈ q.states, ∃ u ∈ out, covers u s := by
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp h
  obtain ⟨eq,sub⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨q,hq,of_decide_eq_true eq,?_⟩
  intro s hs
  exact List.any_eq_true.mp (List.all_eq_true.mp sub s hs)

theorem applied {table : List Row} (steps : table.all (checkRow table)) {l r : Row} {e : Nat} (hl : l ∈ table) (hr : r ∈ table)
    (ok : together l.ends.y r.ends.x) (he : e ∈ edges) : test table l r e := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp steps l hl) r hr
  simp only [ok, Bool.not_true, Bool.false_or] at a
  exact List.all_eq_true.mp a e he

theorem splitOutput {l r : Row} {e : Nat} {t : State} (h : t ∈ outputs l r e) :
    ∃ u ∈ l.states, ∃ v ∈ r.states, t ∈ combine l.ends.y e u v := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
  exact ⟨u,hu,List.mem_flatMap.mp h⟩

/-- One row for the actual corner histories is supported by markings
of the given tree. Different states can use different markings. -/
theorem lowerBound {table : List Row} (baseCases : checkBase table)
    (steps : table.all (checkRow table)) {a l} (h : Admissible a l) :
    ∃ q ∈ table, q.ends = l ∧ ∀ s ∈ q.states, Marked a l s := by
  induction h with
  | @side x y e hx hy he hxy =>
    have a := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp baseCases x hx) y hy) e he
    simp only [hxy, Bool.not_true, Bool.false_or] at a
    obtain ⟨q,hq,eq,h⟩ := unpack a
    refine ⟨q,hq,eq,?_⟩
    intro s hs
    obtain ⟨t,ht,hc⟩ := h s hs
    exact .side ht hc
  | @fork a b l r e _ _ he ok legal' ia ib =>
    obtain ⟨i,hi,rfl,im⟩ := ia
    obtain ⟨j,hj,rfl,jm⟩ := ib
    have c := (Bool.and_eq_true_iff.mp (applied steps hi hj ok he)).1
    simp only [legal', Bool.not_true, Bool.false_or] at c
    obtain ⟨q,hq,eq,h⟩ := unpack c
    refine ⟨q,hq,eq,?_⟩
    intro s hs
    obtain ⟨t,ht,hc⟩ := h s hs
    obtain ⟨u,hu,v,hv,hp⟩ := splitOutput ht
    exact .fork (im u hu) (jm v hv) ok hp hc

/-- Final join along a boundary edge. No pending request survives
unless the last edge itself supplies the required all-off seed. -/
theorem fromTable {table : List Row} (baseCases : checkBase table)
    (steps : table.all (checkRow table)) {a b l r e} (ha : Admissible a l) (hb : Admissible b r)
    (he : e ∈ edges) (ok : together l.y r.x)
    (leg : legal (update l.x r.y e true)) :
    ∃ u v t, Marked a l u ∧ Marked b r v ∧
      t ∈ combine l.y e u v ∧ finalOK e t := by
  obtain ⟨i,hi,rfl,im⟩ := lowerBound baseCases steps ha
  obtain ⟨j,hj,rfl,jm⟩ := lowerBound baseCases steps hb
  have c := (Bool.and_eq_true_iff.mp (applied steps hi hj ok he)).2
  simp only [leg, Bool.not_true, Bool.false_or] at c
  obtain ⟨t,ht,good⟩ := List.any_eq_true.mp c
  obtain ⟨u,hu,v,hv,hp⟩ := splitOutput ht
  exact ⟨u,v,t,im u hu,jm v hv,hp,good⟩

private def block0 : List Row := [
  row 0 0 0 0 3 0 0 0,
  row 0 1 0 1 2 0 0 0,
  row 0 2 0 2 3 0 0 0,
  row 0 3 0 2 2 0 0 0,
  row 0 4 0 1 3 0 0 0]

private def block1 : List Row := [
  row 0 4 0 2 2 0 0 0,
  row 0 5 0 1 3 0 0 0,
  row 0 6 0 1 2 0 0 0,
  row 1 0 1 0 2 0 0 0,
  row 1 1 1 1 1 0 0 0]

private def block2 : List Row := [
  row 1 2 1 2 2 1 1 0,
  row 1 3 1 2 2 1 1 0,
  row 1 4 0 2 3 1 1 1,
  row 1 4 1 1 3 0 0 0,
  row 1 4 1 2 0 1 1 0]

private def block3 : List Row := [
  row 1 4 1 2 2 0 0 0,
  row 1 5 1 1 2 0 0 0,
  row 1 6 1 1 1 0 0 0,
  row 2 0 2 0 3 0 0 0,
  row 2 1 2 1 2 1 1 0]

private def block4 : List Row := [
  row 2 2 2 2 3 2 2 0,
  row 2 3 2 2 2 2 2 0,
  row 2 4 1 2 3 2 2 2,
  row 2 4 2 1 3 1 1 1,
  row 2 4 2 2 2 1 1 0]

private def block5 : List Row := [
  row 2 5 2 1 3 1 1 0,
  row 2 6 2 1 2 1 1 0,
  row 2 6 2 1 3 1 0 0,
  row 3 0 2 0 2 0 0 0,
  row 3 1 2 1 2 1 1 0]

private def block6 : List Row := [
  row 3 2 2 2 2 2 2 0,
  row 3 4 1 2 2 2 2 0,
  row 3 4 2 1 2 1 1 0,
  row 3 5 2 1 2 1 1 0,
  row 3 6 2 1 2 0 0 0]

private def block7 : List Row := [
  row 4 0 1 0 3 0 0 0,
  row 4 0 2 0 2 0 0 0,
  row 4 1 1 1 3 0 0 0,
  row 4 1 2 0 3 1 1 1,
  row 4 1 2 1 0 1 1 0]

private def block8 : List Row := [
  row 4 1 2 1 2 0 0 0,
  row 4 2 1 2 3 1 1 1,
  row 4 2 2 1 3 2 2 2,
  row 4 2 2 2 2 1 1 0,
  row 4 3 1 2 2 1 1 0]

private def block9 : List Row := [
  row 4 3 2 1 2 2 2 0,
  row 4 4 0 2 3 1 1 1,
  row 4 4 1 1 3 0 0 0,
  row 4 4 1 2 0 2 2 2,
  row 4 4 1 2 2 1 1 0]

private def block10 : List Row := [
  row 4 4 2 0 3 1 1 1,
  row 4 4 2 1 0 2 2 2,
  row 4 4 2 1 2 1 1 0,
  row 4 4 2 2 0 2 2 0,
  row 4 5 1 1 3 0 0 0]

private def block11 : List Row := [
  row 4 5 2 0 3 1 1 1,
  row 4 5 2 1 2 0 0 0,
  row 4 6 1 1 2 0 0 0,
  row 4 6 2 0 2 1 1 0,
  row 4 6 2 1 0 1 1 0]

private def block12 : List Row := [
  row 5 0 1 0 3 0 0 0,
  row 5 1 1 1 2 0 0 0,
  row 5 2 1 2 3 1 1 0,
  row 5 3 1 2 2 1 1 0,
  row 5 4 0 2 3 1 1 1]

private def block13 : List Row := [
  row 5 4 1 1 3 0 0 0,
  row 5 4 1 2 2 0 0 0,
  row 5 5 1 1 3 0 0 0,
  row 5 6 1 1 2 0 0 0,
  row 6 0 1 0 2 0 0 0]

private def block14 : List Row := [
  row 6 1 1 1 1 0 0 0,
  row 6 2 1 2 2 1 1 0,
  row 6 2 1 2 3 1 0 0,
  row 6 3 1 2 2 0 0 0,
  row 6 4 0 2 2 1 1 0]

private def block15 : List Row := [
  row 6 4 1 1 2 0 0 0,
  row 6 4 1 2 0 1 1 0,
  row 6 5 1 1 2 0 0 0,
  row 6 6 1 1 1 0 0 0]

private def table : List Row :=
  block0 ++ (block1 ++ (block2 ++ (block3 ++
   (block4 ++ (block5 ++ (block6 ++ (block7 ++
   (block8 ++ (block9 ++ (block10 ++ (block11 ++
   (block12 ++ (block13 ++ (block14 ++ block15))))))))))))))

private theorem baseCases : checkBase table := by decide +kernel

private theorem appendChecks {a b : List Row} (s : a.all (checkRow table))
    (t : b.all (checkRow table)) : (a ++ b).all (checkRow table) := by
  simp [List.all_append, s, t]

private theorem pass0 : block0.all (checkRow table) := by decide +kernel
private theorem pass1 : block1.all (checkRow table) := by decide +kernel
private theorem pass2 : block2.all (checkRow table) := by decide +kernel
private theorem pass3 : block3.all (checkRow table) := by decide +kernel
private theorem pass4 : block4.all (checkRow table) := by decide +kernel
private theorem pass5 : block5.all (checkRow table) := by decide +kernel
private theorem pass6 : block6.all (checkRow table) := by decide +kernel
private theorem pass7 : block7.all (checkRow table) := by decide +kernel
private theorem pass8 : block8.all (checkRow table) := by decide +kernel
private theorem pass9 : block9.all (checkRow table) := by decide +kernel
private theorem pass10 : block10.all (checkRow table) := by decide +kernel
private theorem pass11 : block11.all (checkRow table) := by decide +kernel
private theorem pass12 : block12.all (checkRow table) := by decide +kernel
private theorem pass13 : block13.all (checkRow table) := by decide +kernel
private theorem pass14 : block14.all (checkRow table) := by decide +kernel
private theorem pass15 : block15.all (checkRow table) := by decide +kernel

private theorem steps : table.all (checkRow table) :=
  appendChecks pass0 (appendChecks pass1
    (appendChecks pass2 (appendChecks pass3
    (appendChecks pass4 (appendChecks pass5
    (appendChecks pass6 (appendChecks pass7
    (appendChecks pass8 (appendChecks pass9
    (appendChecks pass10 (appendChecks pass11
    (appendChecks pass12 (appendChecks pass13
    (appendChecks pass14 pass15))))))))))))))

/-- Final join along a boundary edge. No pending request survives
unless the last edge itself supplies the required all-off seed. -/
theorem complete {a b l r e} (ha : Admissible a l) (hb : Admissible b r)
    (he : e ∈ edges) (ok : together l.y r.x)
    (leg : legal (update l.x r.y e true)) :
    ∃ u v t, Marked a l u ∧ Marked b r v ∧
      t ∈ combine l.y e u v ∧ finalOK e t :=
  fromTable (table := table) baseCases steps ha hb he ok leg

#print axioms complete
end PolygonSelection
