import Std
namespace Adam.TriangleSwitch

-- The bits follow the three edges in the original cyclic orientation.
inductive Edge | a | b | c deriving DecidableEq
def bit (m : Nat) : Edge → Bool
  | .a => m.testBit 0
  | .b => m.testBit 1
  | .c => m.testBit 2

def other : Edge → Edge × Edge
  | .a => (.b,.c)
  | .b => (.a,.c)
  | .c => (.a,.b)

inductive Pattern
  | outside
  | one (e : Edge) (d : Bool)
  | two (missing : Edge) (d : Bool)
  | triangle

def hit (m : Nat) : Pattern → Int
  | .outside => 1
  | .one e d => if bit m e == d then 1 else 0
  | .two e d => if bit m (other e).1 == d && bit m (other e).2 == d then 1 else 0
  | .triangle => if m == 0 || m == 7 then 1 else 0

def q (m : Nat) : Pattern → Int
  | p@(.two _ _) => hit m p
  | _ => 0

def tr : Pattern → Int
  | .triangle => 1
  | _ => 0

-- Singleton toggles from 0 go to 1,2,4; from 7 they go to 6,5,3.
abbrev localLaw (p : Pattern) : Prop :=
  hit 7 p - hit 0 p =
    (hit 1 p - hit 0 p) + (hit 2 p - hit 0 p) + (hit 4 p - hit 0 p) +
    q 0 p + q 7 p + 3*tr p

theorem truthTable (p : Pattern) : localLaw p := by
  cases p with
  | outside | triangle => decide +revert
  | one e d | two e d => cases e <;> cases d <;> decide +revert

def sum (f : Pattern → Int) (ps : List Pattern) := (ps.map f).sum

theorem switch (ps : List Pattern) :
    sum (hit 7) ps - sum (hit 0) ps =
      (sum (hit 1) ps - sum (hit 0) ps) + (sum (hit 2) ps - sum (hit 0) ps) +
      (sum (hit 4) ps - sum (hit 0) ps) + sum (q 0) ps + sum (q 7) ps + 3*sum tr ps := by
  induction ps with
  | nil => simp [sum]
  | cons p t ih =>
    have law := truthTable p
    unfold localLaw at law
    simp [sum] at *
    omega

private theorem qpos (m : Nat) (ps : List Pattern) : 0 ≤ sum (q m) ps := by
  induction ps with
  | nil => simp [sum]
  | cons p t ih =>
    have h : 0 ≤ q m p := by cases p <;> simp [q, hit] <;> split <;> decide
    change 0 ≤ q m p + sum (q m) t
    omega

theorem strictMinimum (ps : List Pattern) (once : sum tr ps = 1)
    (a : sum (hit 0) ps ≤ sum (hit 1) ps)
    (b : sum (hit 0) ps ≤ sum (hit 2) ps)
    (c : sum (hit 0) ps ≤ sum (hit 4) ps) :
    sum (hit 0) ps + 3 ≤ sum (hit 7) ps := by
  have h := switch ps
  have := qpos 0 ps
  have := qpos 7 ps
  omega

def mask : Edge → Nat
  | .a => 1
  | .b => 2
  | .c => 4

def qe (e : Edge) (m : Nat) : Pattern → Int
  | p@(.two missing _) => if e == missing then 0 else hit m p
  | _ => 0

theorem opposite (e : Edge) (ps : List Pattern) :
    (sum (hit (mask e)) ps - sum (hit 0) ps) +
    (sum (hit (7-mask e)) ps - sum (hit 7) ps) =
    -(2 * sum tr ps + sum (qe e 0) ps + sum (qe e 7) ps) := by
  induction ps with
  | nil => simp [sum]
  | cons p t ih =>
    have h : (hit (mask e) p - hit 0 p) + (hit (7-mask e) p - hit 7 p) =
      -(2*tr p + qe e 0 p + qe e 7 p) := by
      cases e <;> cases p with
      | outside | triangle => decide
      | one i d | two i d => cases i <;> cases d <;> decide
    simp [sum] at *
    omega

-- Two simultaneous flips out of a cyclic orientation cost at least the sum
-- of their singleton changes, plus the one distinguished triangle.
theorem doubleFlip (i j : Edge) (ne : i ≠ j) (ps : List Pattern) :
    sum (hit (mask i + mask j)) ps + sum (hit 0) ps ≥
      sum (hit (mask i)) ps + sum (hit (mask j)) ps + sum tr ps := by
  induction ps with
  | nil => simp [sum]
  | cons p t ih =>
    have h : hit (mask i + mask j) p + hit 0 p ≥
        hit (mask i) p + hit (mask j) p + tr p := by
      cases i <;> cases j <;> first | contradiction | (
        cases p with
        | outside | triangle => decide
        | one e d | two e d => cases e <;> cases d <;> decide)
    simp [sum] at *
    omega

#print axioms doubleFlip
#print axioms opposite
#print axioms switch
#print axioms strictMinimum
end Adam.TriangleSwitch
