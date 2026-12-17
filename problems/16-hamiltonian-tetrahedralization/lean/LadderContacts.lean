import Lean

/-!
Contact calculus for subdividing an edge of a triangulated sphere.
Rows and ends are labelled by Booleans. A two-column block with arbitrary
single passage is a primitive of this combinatorial model. Its geometric
realization is proved separately in the paper.
-/
namespace LadderContacts

/-- From row a to row b across n columns. A single column exchanges rows. -/
inductive Across : Nat → Bool → Bool → Prop where
  | empty (a) : Across 0 a a
  | one (a) : Across 1 a (!a)
  | two (a b) : Across 2 a b
  | join {n m a b c} : Across n a b → Across m b c → Across (n+m) a c

theorem flexible (m : Nat) (a b : Bool) : Across (m+2) a b := by
  induction m generalizing b with
  | zero => exact Across.two a b
  | succ m ih =>
    have h := Across.join (ih (!b)) (Across.one (!b))
    simpa only [Bool.not_not] using h

theorem reverseRows (m : Nat) (a : Bool) : Across (m+1) a (!a) := by
  cases m with
  | zero => exact Across.one a
  | succ m => exact flexible m a (!a)

/-- A U-shaped visit has its ends on the same side of a nonempty arm. -/
inductive Return : Nat → Prop where
  | unit : Return 1
  | rails {n} : Return n → Return (n+1)

theorem turnBack (n : Nat) : Return (n+1) := by
  induction n with
  | zero => exact Return.unit
  | succ _ ih => exact Return.rails ih

inductive Port where
  | tl | tr | bl | br
  deriving DecidableEq, Repr

inductive Outside where
  | single (a b : Port)
  | H
  | V
  deriving DecidableEq, Repr

open Port Outside

def port (right bottom : Bool) : Port :=
  if bottom then (if right then br else bl) else (if right then tr else tl)

def index : Port → Nat
  | tl => 0
  | tr => 1
  | bl => 2
  | br => 3

def pair (a b : Port) : Outside :=
  if index a ≤ index b then single a b else single b a

def sameEnd (d : Bool) := pair (port d false) (port d true)

def checks : List (Outside × Outside) :=
  [(single tl tr,single tl bl), (single tl tr,single tr br),
   (single bl br,single tl bl), (single bl br,single tr br),
   (single tl tr,H), (single bl br,H),
   (single tl bl,V), (single tr br,V),
   (single tr bl,H), (single tl br,H)]

/-- l is the arm toward side d, r the arm toward !d. The marked row
is b. The first index of Works specifies whether the rung is used.
At four contacts the exterior must give the other pairing. -/
inductive Works (d b : Bool) (l r : Nat) : Bool → Outside → Prop where
  | straight : Works d b l r false V
  | farReturn : Return r → Works d b l r false (sameEnd d)
  | nearReturn : Return l → Works d b l r false (sameEnd (!d))
  | rungEnd : r = 0 → Works d b l r true (sameEnd d)
  | rungSplit : Return r → Works d b l r true H
  | rungThrough {x y} : Across l b x → Across r (!b) y →
      Works d b l r true (pair (port d x) (port (!d) y))

def alternative (w : Outside → Prop) :=
  ∃ p ∈ checks, w p.1 ∧ w p.2

theorem localTest (d b turn : Bool) (l r : Nat) (many : 0 < l+r) :
    alternative (Works d b l r turn) := by
  cases turn with
  | false =>
    cases r with
    | succ r =>
      refine ⟨(sameEnd d,V),?_,Works.farReturn (turnBack r),Works.straight⟩
      cases d <;> decide
    | zero =>
      cases l with
      | zero => omega
      | succ l =>
        refine ⟨(sameEnd (!d),V),?_,Works.nearReturn (turnBack l),Works.straight⟩
        cases d <;> decide
  | true =>
    cases r with
    | zero =>
      cases l with
      | zero => omega
      | succ l =>
        refine ⟨(pair (port d (!b)) (port (!d) (!b)),sameEnd d),?_,
          Works.rungThrough (reverseRows l b) (Across.empty (!b)),Works.rungEnd rfl⟩
        cases d <;> cases b <;> decide
    | succ r =>
      cases l with
      | zero =>
        refine ⟨(pair (port d b) (port (!d) (!(!b))),H),?_,
          Works.rungThrough (Across.empty b) (reverseRows r (!b)),Works.rungSplit (turnBack r)⟩
        cases d <;> cases b <;> decide
      | succ l =>
        refine ⟨(pair (port d (!b)) (port (!d) (!(!b))),H),?_,
          Works.rungThrough (reverseRows l b) (reverseRows r (!b)),Works.rungSplit (turnBack r)⟩
        cases d <;> cases b <;> decide

#print axioms flexible
#print axioms reverseRows
#print axioms turnBack
#print axioms localTest

end LadderContacts
