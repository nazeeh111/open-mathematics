import InteriorCuts
import ExposedTurn

/-! Keep the ranking, the direction of traversal and both pages.
Switch the initial parity of the height. Every sign changes and each
height h becomes 1-h. The marks N and S are unchanged. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- The same path with the other choice of starting sign. -/
def otherSign (r : Road) : Road := ⟨r.len,r.wall,fun i => !r.dir i⟩

theorem other_side (r : Road) (i : Nat) :
    r.otherSign.side i = !r.side i := by
  change ((!r.dir i) == r.face i) = !(r.dir i == r.face i)
  cases r.dir i <;> cases r.face i <;> rfl

theorem Good.otherSign (g : r.Good) : r.otherSign.Good := by
  refine ⟨@g.unique,@g.seam,@g.along,?_⟩
  intro i l
  rw [other_side,other_side,g.flip l]

theorem other_straight (r : Road) (i : Nat) :
    r.otherSign.straight i ↔ r.straight i := by
  change ((!r.dir i) = (!r.dir (i+1))) ↔ r.dir i = r.dir (i+1)
  simp

theorem other_base (r : Road) (i : Nat) :
    r.otherSign.base i = 1 - r.base i := by
  cases h : r.dir i <;> simp [base,otherSign,h]

theorem other_weight (r : Road) (i : Nat) :
    r.otherSign.weight i = -r.weight i := by
  rw [weight_eq,weight_eq]
  change (if (!r.dir i) then r.paint i else -r.paint i) = _
  cases r.dir i <;> simp

theorem other_signal (r : Road) (i k : Nat) :
    r.otherSign.signal i k = -r.signal i k := by
  by_cases t : r.transit i k
  · rw [signal_on (show r.otherSign.transit i k from t),signal_on t,other_weight]
  rw [signal_off (show ¬r.otherSign.transit i k from t),signal_off t,Int.neg_zero]

theorem other_total (r : Road) (i k : Nat) :
    total (r.otherSign.signal i) k = -total (r.signal i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total_step,total_step,other_signal,ih]
    omega

theorem other_rise (r : Road) (i : Nat) :
    riseOf (r.otherSign.read i (i+1)) = -riseOf (r.read i (i+1)) := by
  let bit := decide (r.wall i false < r.wall (i+1) false) == !r.face i
  change riseOf (glyph true (!r.dir i) (!r.dir (i+1)) bit) =
    -riseOf (glyph true (r.dir i) (r.dir (i+1)) bit)
  generalize bit = b
  cases r.dir i <;> cases r.dir (i+1) <;> cases b <;> rfl

theorem other_turn (r : Road) (i k : Nat) :
    turn (r.otherSign.letters i k) = -turn (r.letters i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [letters, turn, List.map_cons, List.sum_cons, other_rise]
    have h := ih (i+1)
    unfold turn at h
    omega

theorem other_level (r : Road) (i : Nat) :
    r.otherSign.level i = 1 - r.level i := by
  rw [level,level,other_base,other_turn]
  omega

#print axioms Good.otherSign
#print axioms other_level
end Morgan.Bank.Road
