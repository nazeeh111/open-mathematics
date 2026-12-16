import Truth
import ThreeRowReduction

/-! The complete set of satisfying assignments, read from physical cells. -/
namespace ThreeRows.Truth
open Stamps Encoding Transmission Seams Columns
open MapFolding (ValidStack)

variable {t l : Nat} {f : Formula t l}

def Throughout (f : Formula t l) (o : Face (program f) → Face (program f) → Prop)
    (v : Fin t → Bool) :=
  ∀ s, 1 ≤ s → ∀ hs : s ≤ (program f).K, ∀ u c, Displays f o s hs u c v

/-- Even with no comparisons imposed on the map, the same assignment is
read from every interior guard, in any of the three rows. -/
theorem read_all {o} (ok : ValidStack (reduce f) o) :
    ∃ v, Models f v ∧ Throughout f o v := by
  obtain ⟨r,h,seen⟩ := seam_order (f := program f) ok
  exact ⟨_,sound h, fun _ lo hs u c => displays seen lo hs u c⟩

theorem write_all {v} (h : Models f v) :
    ∃ o, ValidStack (reduce f) o ∧ Throughout f o v := by
  obtain ⟨r,valid,rfl⟩ := lift h
  obtain ⟨o,ok,seen⟩ := (seam_image (program f) r).mp valid
  exact ⟨o,ok,fun _ lo hs u c => displays seen lo hs u c⟩

/-- At any chosen position the image is exact. There is no uniqueness
claim about the fold lying over a given assignment. -/
theorem assignment_image (f : Formula t l) (v : Fin t → Bool) (s : Nat) (lo : 1 ≤ s)
    (hs : s ≤ (program f).K) (u : Fin 3) (c : Fin 7) :
    Models f v ↔ ∃ o, ValidStack (reduce f) o ∧ Displays f o s hs u c v := by
  constructor
  · intro h
    obtain ⟨o,ok,all⟩ := write_all h
    exact ⟨o,ok,all s lo hs u c⟩
  · rintro ⟨o,ok,here⟩
    obtain ⟨v',h,all⟩ := read_all (f := f) ok
    rw [here.unique (all s lo hs u c)]
    exact h

end ThreeRows.Truth
