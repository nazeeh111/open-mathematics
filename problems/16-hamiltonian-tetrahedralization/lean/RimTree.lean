import Std

/-!
Visits through an ordered trivalent tree with vertices inserted on its
leaf cycle. The finite local table is the path gluing table of the paper.
A word is a list of individually available states. We prove the word
bounds by induction over every allowed binary decomposition, then check
the joins and the two directions of a prescribed terminal. The geometric
application and the interpretation of the local path pairings are separate.
-/

namespace RimTree

set_option maxHeartbeats 0
set_option maxRecDepth 8000

/-- L,U,R denote one active terminal linked to the indicated exterior connection.
The first three states instead mean that the indicated connection
is omitted and there is no terminal. -/
inductive Visit
  | skipL | skipU | skipR | L | U | R | A | B
  deriving BEq, DecidableEq, Repr
open Visit

/-- Join the two stems at the parent and join the two inner horizontal
connections, accepting only paths. This is the table in the paper. -/
def glue : Visit → Visit → Option Visit
  | skipL, skipU => some skipL
  | skipU, skipR => some skipR
  | skipR, skipL => some skipU
  | L, skipL => some A
  | U, skipL => some R
  | R, skipR => some U
  | A, skipU => some A
  | B, skipU => some B
  | B, skipR => some L
  | skipL, L => some U
  | skipL, A => some R
  | skipU, A => some A
  | skipU, B => some B
  | skipR, U => some L
  | skipR, R => some B
  | _, _ => none

def closes : Visit → Visit → Bool
  | L, R | U, U | R, L | A, A | B, B => true
  | skipL, skipR | skipR, skipL | skipU, skipU => true
  | _, _ => false

inductive Kind
  | plain | through | terminal | both | one | two | three
  deriving BEq, DecidableEq, Repr
open Kind

/-- The first four kinds have fixed end use, the last three allow
an end to be chosen at one of the designated positions if needed. -/
def words : Kind → List (List Visit)
  | plain => [[skipL,skipU,skipR]]
  | through => [[skipL,skipU],[skipL,skipR],[skipU,skipR]]
  | terminal => [[U,R,A],[L,U,B],[L,R,A,B]]
  | both => [[L,U],[U,R],[U,A],[R,A],[L,B],[U,B],[A,B]]
  | one => [[skipU,skipR,U,R,A], [skipL,skipR,L,R,A,B],
            [skipL,skipU,L,U,A,B]]
  | two => [[skipR,L,U,A,B], [skipU,skipR,U,R,A,B],
            [skipU,L,R,A,B], [skipL,skipR,L,R,A,B],
            [skipL,U,R,A,B], [skipL,skipU,L,U,A,B], [skipL,skipU,skipR,U,A,B]]
  | three => [[L,U],[U,R],[U,A],[R,A],[L,B],[U,B],[A,B]]

inductive Tip
  | bare | wl | wr | el | er | ew | we | choice
  deriving DecidableEq, Repr
open Tip

def category : Tip → Kind
  | bare => plain
  | wl | wr => through
  | el | er => terminal
  | ew | we => both
  | choice => one

def tipStates : Tip → List Visit
  | bare => [skipL,skipU,skipR]
  | wl => [skipU,skipR]
  | wr => [skipL,skipU]
  | el => [U,R,A]
  | er => [L,U,B]
  | ew => [R,A]
  | we => [L,B]
  | choice => [skipU,skipR,U,R,A]

def joins : List (Kind × Kind × Kind) :=
  [(plain,plain,plain),
   (through,plain,through), (plain,through,through),
   (terminal,plain,terminal), (plain,terminal,terminal),
   (both,plain,both), (plain,both,both),
   (terminal,through,both), (through,terminal,both),
   (one,plain,one), (plain,one,one),
   (two,plain,two), (plain,two,two), (one,one,two),
   (three,plain,three), (plain,three,three),
   (one,two,three), (two,one,three)]

inductive Patch
  | leaf (t : Tip)
  | node (l r : Patch)

inductive Legal : Patch → Kind → Prop
  | leaf (t : Tip) : Legal (.leaf t) (category t)
  | node {a b x y z} : Legal a x → Legal b y → (x,y,z) ∈ joins →
      Legal (.node a b) z

inductive Realizes : Patch → Visit → Prop
  | leaf {t s} : s ∈ tipStates t → Realizes (.leaf t) s
  | node {a b u v s} : Realizes a u → Realizes b v → glue u v = some s →
      Realizes (.node a b) s

def supported (l r : List Visit) (s : Visit) : Bool :=
  l.any fun u => r.any fun v => decide (glue u v = some s)

def transition (j : Kind × Kind × Kind) : Bool :=
  (words j.1).all fun l => (words j.2.1).all fun r =>
    (words j.2.2).any fun q => q.all (supported l r)

private theorem transitions : joins.all transition := by decide +kernel

theorem invariant {p k} (h : Legal p k) :
    ∃ q ∈ words k, ∀ s ∈ q, Realizes p s := by
  induction h with
  | leaf t =>
    have hw : tipStates t ∈ words (category t) := by
      cases t <;> simp [tipStates, category, words]
    exact ⟨tipStates t, hw, fun _ hs => .leaf hs⟩
  | @node a b x y z _ _ j left right =>
    obtain ⟨l,hl,ul⟩ := left
    obtain ⟨r,hr,ur⟩ := right
    have f : (words x).all fun p => (words y).all fun q =>
        (words z).any fun w => w.all (supported p q) :=
      List.all_eq_true.mp transitions _ j
    obtain ⟨q,hq,uses⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp f l hl) r hr)
    refine ⟨q,hq,?_⟩
    intro s hs
    have e : l.any (fun u => r.any fun v => decide (glue u v = some s)) :=
      List.all_eq_true.mp uses s hs
    obtain ⟨u,hu,f⟩ := List.any_eq_true.mp e
    obtain ⟨v,hv,g⟩ := List.any_eq_true.mp f
    exact .node (ul u hu) (ur v hv) (of_decide_eq_true g)

/-- The ordered kinds for two through markers, assigned positions, a prescribed
end among four, or five free positions split as two and three. -/
def splits : List (Kind × Kind) :=
  [(through,through), (terminal,terminal), (terminal,both), (both,terminal),
   (both,two), (two,both), (two,three), (three,two)]

def matched (l r : List Visit) : Bool :=
  l.any fun u => r.any (closes u)

private theorem finish : splits.all (fun j =>
    (words j.1).all fun l => (words j.2).all (matched l)) := by decide +kernel

theorem closure {a b x y} (ha : Legal a x) (hb : Legal b y)
    (h : (x,y) ∈ splits) :
    ∃ u v, Realizes a u ∧ Realizes b v ∧ closes u v := by
  obtain ⟨l,hl,ul⟩ := invariant ha
  obtain ⟨r,hr,ur⟩ := invariant hb
  have f : (words x).all fun p => (words y).all (matched p) :=
    List.all_eq_true.mp finish _ h
  have e : l.any (fun u => r.any (closes u)) :=
    List.all_eq_true.mp (List.all_eq_true.mp f l hl) r hr
  obtain ⟨u,hu,g⟩ := List.any_eq_true.mp e
  obtain ⟨v,hv,hc⟩ := List.any_eq_true.mp g
  exact ⟨u,v,ul u hu,ur v hv,hc⟩

def directions (left : Bool) : List Visit := if left then [A] else [U,R]

private theorem choices (left : Bool) :
    [one,two].all (fun k => (words k).all (matched (directions left))) := by
  cases left <;> decide +kernel

/-- At a detached leaf with an end on the left, prescribe whether it
uses the external link or enters the leaf. -/
theorem directed {b y} (hb : Legal b y) (hy : y ∈ [one,two]) (left : Bool) :
    ∃ u v, u ∈ directions left ∧ Realizes (.leaf el) u ∧
      Realizes b v ∧ closes u v := by
  obtain ⟨r,hr,ur⟩ := invariant hb
  have e : (directions left).any (fun u => r.any (closes u)) :=
    List.all_eq_true.mp (List.all_eq_true.mp (choices left) _ hy) r hr
  obtain ⟨u,hu,g⟩ := List.any_eq_true.mp e
  obtain ⟨v,hv,hc⟩ := List.any_eq_true.mp g
  have use : u ∈ tipStates el := by
    have sub : ∀ s ∈ directions left, s ∈ tipStates el := by
      cases left <;> simp [directions, tipStates] <;> grind
    exact sub u hu
  exact ⟨u,v,hu,.leaf use,ur v hv,hc⟩

#print axioms closure
#print axioms directed
end RimTree
