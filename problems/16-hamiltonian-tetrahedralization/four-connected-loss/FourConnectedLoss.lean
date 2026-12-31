import Std

/-!
Arithmetic and path checks for the four-connected insertion family.
The geometry and the reduction from a mesh to these incidence counts
are proved in the article. Every variable standing for a chosen edge
is zero or one unless the claimed implication already follows without
the upper bound.
-/

namespace FourConnectedLoss

/-- In the eight-cell patch, AE, EF, FH, HG and GD are forced by E, H and G'.
The last hypothesis excludes the proper cycle closed by AB. -/
theorem patch
    {ab bc cd cf a b d : Nat}
    (b1 : bc ≤ 1) (b2 : cd ≤ 1)
    (A : a + ab + 1 = 2)
    (B : b + ab + bc = 2)
    (C : bc + cd + cf = 2)
    (D : d + cd + 1 = 2)
    (F : cf + 2 = 2)
    (openPath : ¬(ab = 1 ∧ bc = 1 ∧ cd = 1)) :
    a = 1 ∧ b = 1 ∧ d = 0 ∧ bc = 1 ∧ cd = 1 ∧ cf = 0 ∧ ab = 0 := by
  omega

/-- One entering edge at the middle cell alone is incompatible with
an ordinary column. The remaining horizontal edges are x,y,z and
the two vertical edges are v,w. -/
theorem ordinary {x y z v w : Nat}
    (bx : x ≤ 1) (bz : z ≤ 1)
    (U : x + v = 2) (D : y + v + w + 1 = 2) (W : z + w = 2) :
    False := by omega

def middle (x y z : Nat) : Prop := x = 0 ∧ y = 1 ∧ z = 0

/-- In a split central column the two outer cells already meet a
prescribed path. An odd cut count on the right forces a singleton
middle crossing on at least one side. -/
theorem splitColumn {x y z X Y Z v w : Nat}
    (by1 : y ≤ 1) (by2 : Y ≤ 1)
    (right : X + Y + Z = 1 ∨ X + Y + Z = 3)
    (U : x + X + v + 1 = 2)
    (D : y + Y + v + w = 2)
    (W : z + Z + w + 1 = 2)
    (bv : v ≤ 1) (bw : w ≤ 1) :
    middle x y z ∨ middle X Y Z := by
  unfold middle
  omega

/-- For an unsplit central column the bypass supplies one crossing
at each cut. At least one of the cuts uses the bypass alone. -/
theorem unsplitColumn {x z X Z : Nat}
    (bz : z ≤ 1) (bZ : Z ≤ 1)
    (left : x + z = 0 ∨ x + z = 2)
    (right : X + Z = 0 ∨ X + Z = 2)
    (forced : x + X + 1 ≤ 2) :
    (x = 0 ∧ z = 0) ∨ (X = 0 ∧ Z = 0) := by omega

/-- Two threshold predicates change at the same steps of a walk. -/
def Sync (i j : Nat) (x : Nat) : List Nat → Prop
  | [] => True
  | y :: ys => ((x < i ↔ y < i) ↔ (x < j ↔ y < j)) ∧ Sync i j y ys

theorem synchronized {i j x : Nat} {ys : List Nat}
    (start : x < i ↔ x < j) (walk : Sync i j x ys) :
    ∀ y ∈ ys, (y < i ↔ y < j) := by
  induction ys generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [Sync] at walk
    have hz : z < i ↔ z < j := by
      have w := walk.1
      omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact hz
    · exact ih hz walk.2 y h

theorem twoCuts {i j x : Nat} {ys : List Nat}
    (h : i < j) (left : x < i) (seen : i ∈ ys)
    (walk : Sync i j x ys) : False := by
  have start : x < i ↔ x < j := by omega
  have hi := synchronized start walk i seen
  omega

/-- The two coordinates of each entry record losses in consecutive
side cells. If at least one per pair disappears, count those losses. -/
def losses : List (Nat × Nat) → Nat
  | [] => 0
  | p :: more => p.1 + p.2 + losses more

theorem arm {pairs : List (Nat × Nat)}
    (forced : ∀ p ∈ pairs, 1 ≤ p.1 + p.2) :
    3*pairs.length ≤ 2*pairs.length + losses pairs := by
  induction pairs with
  | nil => simp [losses]
  | cons p rest ih =>
    have hp := forced p (by simp)
    have hr := ih (fun q h => forced q (by simp [h]))
    simp only [List.length_cons, losses]
    omega

theorem pathCost {k b broken intact exterior : Nat}
    (size : 3*k + 2 ≤ b) (count : b ≤ broken + intact)
    (lost : broken ≤ exterior)
    (cases : 3*k ≤ exterior ∨ intact ≤ 2) :
    3*k ≤ exterior := by omega

end FourConnectedLoss

#print axioms FourConnectedLoss.patch
#print axioms FourConnectedLoss.ordinary
#print axioms FourConnectedLoss.splitColumn
#print axioms FourConnectedLoss.unsplitColumn
#print axioms FourConnectedLoss.synchronized
#print axioms FourConnectedLoss.twoCuts
#print axioms FourConnectedLoss.arm
#print axioms FourConnectedLoss.pathCost
