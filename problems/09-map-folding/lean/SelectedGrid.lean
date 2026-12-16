import SwitchLabels
import SwitchSettings
import Selection

/-! All variable input locations in the grid of a fixed list of clauses. -/
namespace ThreeRows.Selection
open Stamps Encoding Transmission Switch
open Columns (columns)

variable {t l : Nat}

def layout (f : Formula t l) (s : Fin l → Bool) := programWith (fixed f) (mask t s)
def width (f : Formula t l) := columns (program (fixed f))
def grid (f : Formula t l) (s : Fin l → Bool) : MapFolding.Assignment (width f) :=
  sheet (fixed f) (mask t s)

def left (f : Formula t l) (i : Fin l) := first (fixed f) (gate t i)
def right (f : Formula t l) (i : Fin l) := second (fixed f) (gate t i)

theorem strip (f : Formula t l) (s : Fin l → Bool) :
    Enabled f s ↔ ∃ r, FeasibleReading (layout f s) r :=
  (selection f s).trans (settings _ _)

theorem seams (f : Formula t l) (s u : Fin l → Bool) :
    (grid f s).horizontalMountain = (grid f u).horizontalMountain :=
  (fixed_seams _ _).trans (fixed_seams _ _).symm

theorem pair_positions (f : Formula t l) (i : Fin l) :
    left f i < right f i ∧ right f i < width f-1 ∧
    left f i % 2 = 1 ∧ right f i % 2 = 1 :=
  two_cuts (fixed f) (gate t i)

theorem separate (f : Formula t l) (i j : Fin l) (lt : i.val < j.val) :
    right f i < left f j :=
  Switch.disjoint (fixed f) (i := gate t i) (j := gate t j) lt

theorem exchange (f : Formula t l) (s : Fin l → Bool) (i : Fin l) (r : Fin 3) :
    let b := pair_positions f i
    (grid f s).verticalMountain (r,⟨left f i,Nat.lt_trans b.1 b.2.1⟩) = (!s i) ∧
    (grid f s).verticalMountain (r,⟨right f i,b.2.1⟩) = s i := by
  have h := labels (fixed f) (mask t s) (gate t i) r
  rw [show mask t s (gate t i) = s i from at_gate _ _ _ _] at h
  exact h

private theorem changed_index (s u : Fin l → Bool) (a : Fin (count t l))
    (ne : mask t s a ≠ mask t u a) : ∃ j, s j ≠ u j ∧ a = gate t j := by
  unfold mask combine at ne
  split at ne
  · rename_i b
    exact ⟨⟨a.val,b⟩,ne,Fin.ext rfl⟩
  · contradiction

theorem differences (f : Formula t l) (s u : Fin l → Bool)
    (r : Fin 3) (c : Fin (width f-1)) :
    (grid f s).verticalMountain (r,c) ≠ (grid f u).verticalMountain (r,c) ↔
      ∃ i, s i ≠ u i ∧ (c.val = left f i ∨ c.val = right f i) := by
  unfold grid
  rw [affected]
  constructor
  · rintro ⟨a,ne,e⟩
    obtain ⟨j,d,rfl⟩ := changed_index s u a ne
    exact ⟨j,d,e⟩
  · rintro ⟨j,d,e⟩
    exact ⟨gate t j,by simpa [mask] using d,e⟩

end ThreeRows.Selection
