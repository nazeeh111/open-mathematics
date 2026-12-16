import PinnedCuts
import PinnedSolution
import ThreeRowReduction
import BitLanguage

/-! The variables with assigned values may be anywhere in the
formula. Two cuts per such variable suffice and different blocks
use different cuts. All other creases stay fixed. -/
namespace ThreeRows.Pins
open Stamps Encoding Columns Bounded.Bits

variable {t l : Nat} (f : Formula t l) (s : Setting t)

theorem stack : Possible f s ↔ ∃ o, MapFolding.ValidStack (sheet f s) o :=
  (strip f s).trans ((map_compiler (layout f s)).trans (static_equivalence _))

def bits := Physical.serialize (sheet f s)

theorem well_formed : grid (bits f s) := ⟨ncols f,positive_width f,sheet f s,rfl⟩

theorem exact_word : Possible f s ↔ accepts (bits f s) := by
  have width : ((bits f s).size+3)/5 = ncols f :=
    Physical.width_read (positive_width f) (sheet f s)
  unfold accepts
  rw [width]
  constructor
  · intro h
    refine ⟨positive_width f,Physical.bit_count _,Physical.binary _,?_⟩
    rw [bits,Physical.round_trip]
    exact (stack f s).mp h
  · rintro ⟨_,_,_,h⟩
    rw [bits,Physical.round_trip] at h
    exact (stack f s).mpr h

theorem bound : (bits f s).size ≤ 6300 * (t+l+1)^2 := by
  have h := quadratic_bits f
  rw [(explicit_size f).1] at h
  rw [bits,Physical.bit_count]
  exact h

theorem fold_word : Possible f s ↔ foldable (mapWord (bits f s)) := by
  unfold foldable bits
  rw [as_labels (Physical.binary _)]
  exact exact_word f s

end ThreeRows.Pins
