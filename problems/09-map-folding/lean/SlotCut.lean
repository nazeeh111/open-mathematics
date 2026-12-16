import Endpoints
import SlotKeys

/-! The strip order determines a cut for each test. The selected side of
a neutral copy affects only its ranks. The digits on the grid do not
depend on the cut. -/

namespace ThreeRows.Lift
open Transmission Shape Piece

def finish (f : Program) := 3*f.tests + 3

def style (f : Program) (s : Nat) : Shape :=
  if s = 0 then up
  else if s = finish f then down
  else if s%3 = 1 then down
  else if s%3 = 2 then up
  else test

def testNo (s : Nat) := s / 3 - 1

def pieceOf (letter : Letter) (late : Bool) :=
  match letter with
  | .x => x
  | .y => y
  | .z => if late then zy else zx

private theorem piece_shape (d : Letter) (z : Bool) : shape (pieceOf d z) = test := by
  cases d <;> cases z <;> rfl

private theorem piece_block (d : Letter) (z : Bool) : block (pieceOf d z) = d.block := by
  cases d <;> cases z <;> rfl

def Late (f : Program) (r : Rank) (k i : Nat) :=
  ∃ j < f.p, f.tile k j = .y ∧ r j ≤ r i

noncomputable def choose (f : Program) (r : Rank) (s i : Nat) : Piece := by
  classical
  exact match style f s with
  | up => upright
  | down => reflected
  | test => pieceOf (f.tile (testNo s) i) (decide (Late f r (testNo s) i))

def actual (f : Program) (s i : Nat) : Block :=
  match style f s with
  | up => .G
  | down => .g
  | test => (f.tile (testNo s) i).block

variable {f : Program} {r : Rank} {i j s : Nat}

@[simp] theorem choose_shape (f : Program) (r : Rank) (s i : Nat) :
    shape (choose f r s i) = style f s := by
  unfold choose
  cases style f s
  · rfl
  · rfl
  · exact piece_shape _ _

@[simp] theorem actual_block (f : Program) (r : Rank) (s i : Nat) :
    block (choose f r s i) = actual f s i := by
  unfold choose actual
  cases style f s
  · rfl
  · rfl
  · exact piece_block _ _

theorem first (f : Program) : style f 0 = up := rfl

theorem last (f : Program) : style f (finish f) = down := by
  have pos : finish f ≠ 0 := by unfold finish; omega
  simp [style, pos]

theorem test_exists (hs : s ≤ finish f) (h : style f s = test) : testNo s < f.tests := by
  unfold style finish at *
  unfold testNo
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  omega

theorem consecutive (hs : s < finish f) :
    (style f s = down ↔ style f (s+1) = up) := by
  unfold style finish at *
  repeat' first | split | omega | simp

theorem same_page (hs : s < finish f) :
    lastPage (style f s) = firstPage (style f (s+1)) := by
  simp [lastPage,firstPage, consecutive hs]

private theorem chosen_side (h : FeasibleReading f r) (hs : s ≤ finish f)
    (ht : style f s = test) (hi : i < f.p) :
    group (choose f r s i) = 1 ↔ Late f r (testNo s) i := by
  have hk := test_exists hs ht
  unfold choose
  rw [ht]
  cases hd : f.tile (testNo s) i with
  | x =>
    have hn : ¬ Late f r (testNo s) i := by
      rintro ⟨j,hj,hy,le⟩
      exact Nat.not_le_of_gt (h.tests _ _ _ hk hi hj hd hy) le
    simp [pieceOf,group,hn]
  | y =>
    have hy : Late f r (testNo s) i := ⟨i,hi,hd,Nat.le_refl _⟩
    simp [pieceOf,group,hy]
  | z =>
    simp only [pieceOf]
    split <;> simp_all [group]

private theorem monotone (h : FeasibleReading f r) (hs : s ≤ finish f)
    (hi : i < f.p) (hj : j < f.p) (lt : r i < r j) :
    group (choose f r s i) ≤ group (choose f r s j) := by
  by_cases ht : style f s = test
  · have small : group (choose f r s i) ≤ 1 := by cases choose f r s i <;> decide
    by_cases e : group (choose f r s i) = 1
    · obtain ⟨k,hk,y,le⟩ := (chosen_side h hs ht hi).mp e
      have := (chosen_side h hs ht hj).mpr ⟨k,hk,y,by omega⟩
      omega
    · omega
  · unfold choose
    cases H : style f s <;> first | exact Nat.le_refl _ | contradiction

theorem permitted (h : FeasibleReading f r) (hs : s ≤ finish f)
    (hi : i < f.p) (hj : j < f.p) :
    Permitted (choose f r s i) (choose f r s j) (r i) (r j) := by
  refine ⟨by simp, ?_, monotone h hs hi hj, monotone h hs hj hi⟩
  intro eq
  by_cases diff : i = j
  · rw [diff]
  · exact False.elim (h.distinct i j hi hj diff eq)

end ThreeRows.Lift
