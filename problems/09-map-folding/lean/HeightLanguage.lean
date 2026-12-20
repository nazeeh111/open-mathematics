import PhysicalClassification
import RectangleLink

/-! One explicit word convention and one physical predicate at every height. -/
namespace ThreeRows.Rectangles
open Bounded Bounded.Bits Bounded.Tableau

def sheetAt (h n : Nat) (v : Array Nat) : Sheet where
  height := h
  width := n
  east := fun r c => ((r+c)%2 == 0) ==
    (if r < h ∧ c < n-1 then
      v[r*(2*n-1) + (if r+1 < h then 2*c else c)]! == 0 else false)
  south := fun r c => ((r+c)%2 == 0) ==
    (if r+1 < h ∧ c < n then
      v[r*(2*n-1) + 2*c + (if c+1 < n then 1 else 0)]! == 0 else false)

def atHeight (h : Nat) (w : Word) : Prop :=
  let n := (w.size+h)/(2*h-1)
  0 < h ∧ 0 < n ∧ w.size = (2*h-1)*n-h ∧ Foldable (sheetAt h n (labels w))

theorem at_two (w : Word) :
    atHeight 2 w ↔
    let n := (w.size+2)/3
    0 < n ∧ w.size = 3*n-2 ∧ Foldable (sheetAt 2 n (labels w)) := by
  simp [atHeight]

theorem sheet_three (v : Array Nat) (n : Nat) :
    sheetAt 3 n v = asSheet (Physical.readLabels n v) := by
  unfold sheetAt asSheet
  congr 1
  · funext r c
    simp only [Physical.eastBit,Physical.readLabels]
    simp only [show r+1 < 3 ↔ r < 2 by omega, dite_eq_ite]
  · funext r c
    simp only [Physical.southBit,Physical.readLabels,show r+1 < 3 ↔ r < 2 by omega]
    by_cases h : r < 2 ∧ c < n
    · rw [if_pos h,dif_pos h]
    · rw [if_neg h,dif_neg h]

theorem height_three : atHeight 3 = physicalLanguage := by
  rw [physical_eq]
  funext w
  apply propext
  have binary : ∀ i ∈ labels w, i = 0 ∨ i = 1 := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := Array.mem_map.mp hi
    cases b <;> decide
  have len : (labels w).size = w.size := by simp [labels]
  unfold foldable ThreeRows.accepts
  rw [len]
  simp [atHeight,sheet_three,sheet_equivalence]
  exact fun _ _ _ _ => binary

theorem three_classification :
    NPComplete (atHeight 3) ∧
    (Deterministic (atHeight 3) ↔ ∀ L, Deterministic L ↔ Nondeterministic L) := by
  rw [height_three]
  exact physical_classification

#print axioms three_classification
end ThreeRows.Rectangles
