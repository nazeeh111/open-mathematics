import Std

namespace MapFolding.StripCuts

/-- Endpoints of an old hinge, numbered in bottom-to-top order. -/
structure Hinge where
  lower : Nat
  upper : Nat
  ordered : lower < upper

/-- A cut counts old cells that precede it. It is inside an old hinge
when its lower endpoint precedes the cut and its upper endpoint follows. -/
def Active (e : Hinge) (cut : Nat) : Prop :=
  e.lower < cut ∧ cut ≤ e.upper

/-- The old cell of rank `r` follows both insertion slots in cut `r`. -/
def oldRank (r : Nat) : Nat := 3*r + 2

def firstRank (i : Nat) : Nat := 3*i

def secondRank (j : Nat) : Nat := 3*j + 1

def Alternates (e : Hinge) (i j : Nat) : Prop :=
  (oldRank e.lower < firstRank i ∧ firstRank i < oldRank e.upper ∧
    oldRank e.upper < secondRank j) ∨
  (firstRank i < oldRank e.lower ∧ oldRank e.lower < secondRank j ∧
    secondRank j < oldRank e.upper)

/-- The new hinge alternates with an old hinge exactly if one cut is inside
the old hinge. The first insertion precedes the second when their cuts tie. -/
theorem alternates_iff_disagree (e : Hinge) {i j : Nat} (ordered : i ≤ j) :
    Alternates e i j ↔
      (Active e i ∧ ¬ Active e j) ∨ (Active e j ∧ ¬ Active e i) := by
  unfold Alternates Active oldRank firstRank secondRank
  omega

theorem no_alternation_iff_agree (e : Hinge) {i j : Nat} (ordered : i ≤ j) :
    ¬ Alternates e i j ↔ (Active e i ↔ Active e j) := by
  rw [alternates_iff_disagree e ordered]
  by_cases hi : Active e i <;> by_cases hj : Active e j <;> simp [hi, hj]

/-- For any selected page, the active hinges form a set of old hinges. -/
def activeSet (onPage : Hinge → Prop) (i : Nat) : Hinge → Prop :=
  fun e => onPage e ∧ Active e i

/-- A new hinge avoids every old hinge on its page exactly when its endpoint
cuts have identical active sets. This includes two insertions into one cut. -/
theorem no_page_crossings_iff_same_set (onPage : Hinge → Prop) {i j : Nat}
    (ordered : i ≤ j) :
    (∀ e, onPage e → ¬ Alternates e i j) ↔ activeSet onPage i = activeSet onPage j := by
  constructor
  · intro noCross
    funext e
    apply propext
    exact and_congr_right fun page => (no_alternation_iff_agree e ordered).mp (noCross e page)
  · intro same e page
    have activeEq := congrFun same e
    have agrees : Active e i ↔ Active e j := by
      simpa only [activeSet, page, true_and] using Iff.of_eq activeEq
    exact (no_alternation_iff_agree e ordered).mpr agrees

theorem no_same_cut_crossings (e : Hinge) (i : Nat) : ¬ Alternates e i i :=
  (no_alternation_iff_agree e (Nat.le_refl i)).mpr Iff.rfl

/-- Separate arbitrary same-cut insertions by the index of their chain.
These sparse ranks can be sorted without having to fill unused slots. -/
def insertionRank (cuts : Fin k → Nat) (x : Fin k) : Nat :=
  (k+1) * cuts x + x.val

def retainedRank (k a : Nat) : Nat := (k+1) * a + k

theorem retained_precedes_insertion (cuts : Fin k → Nat) (a : Nat) (x : Fin k) :
    retainedRank k a < insertionRank cuts x ↔ a < cuts x := by
  unfold retainedRank insertionRank
  constructor
  · intro h
    by_cases isLt : a < cuts x
    · exact isLt
    · have mul := Nat.mul_le_mul_left (k+1) (show cuts x ≤ a by omega)
      have pos := x.isLt
      omega
  · intro h
    have mul := Nat.mul_le_mul_left (k+1) h
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at mul
    omega

/-- Nondecreasing cuts induce a valid extension of the inserted chain order. -/
theorem insertionRank_increasing (cuts : Fin k → Nat)
    (weaklyIncreasing : ∀ {x y}, x.val < y.val → cuts x ≤ cuts y)
    {x y : Fin k} (before : x.val < y.val) :
    insertionRank cuts x < insertionRank cuts y := by
  unfold insertionRank
  have mul := Nat.mul_le_mul_left (k+1) (weaklyIncreasing before)
  omega

/-- The chain keeps its order if and only if its cuts are nondecreasing. -/
theorem insertionRank_increasing_iff (cuts : Fin k → Nat) :
    (∀ x y, x.val < y.val → insertionRank cuts x < insertionRank cuts y) ↔
    ∀ x y, x.val < y.val → cuts x ≤ cuts y := by
  constructor
  · intro increasing x y ordered
    by_cases h : cuts x ≤ cuts y
    · exact h
    · have mul := Nat.mul_le_mul_left (k+1) (show cuts y + 1 ≤ cuts x by omega)
      rw [Nat.mul_add, Nat.mul_one] at mul
      have lt := increasing x y ordered
      unfold insertionRank at lt
      have bound := y.isLt
      omega
  · intro monotone x y ordered
    exact insertionRank_increasing cuts (fun {a b} h => monotone a b h) ordered

end MapFolding.StripCuts
