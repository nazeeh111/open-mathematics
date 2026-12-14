import SelectedGrid
import Catalogue
import ThreeRowReduction

/-! A fixed pair of entire seam label strings for each variable count.
The only changes are the pairs of three-crease cuts described in
SelectedGrid. The actual reduction uses just the serialized MV labels.
-/
namespace ThreeRows.Selection
open Stamps Columns Encoding

variable {t l : Nat}

theorem grid_iff (f : Formula t l) (s : Fin l → Bool) :
    Enabled f s ↔ ∃ o, MapFolding.ValidStack (grid f s) o :=
  (strip f s).trans ((map_compiler (layout f s)).trans (static_equivalence _))

theorem mask_iff (f : Formula t l) (s : Fin l → Bool) :
    Enabled f s ↔ accepts (Physical.serialize (grid f s)) := by
  have width : 0 < width f := positive_width (fixed f)
  unfold accepts
  dsimp only
  rw [Physical.width_read width _, Physical.round_trip]
  exact (grid_iff f s).trans ⟨fun h => ⟨width,Physical.bit_count _,Physical.binary _,h⟩,
    fun h => h.2.2.2⟩

/-- All triples of t names are present in the layout, and only the
indicator of a triple's occurrence in the formula affects the labels. -/
def encode (f : Formula t l) := Physical.serialize (grid (universal t) (present f))

theorem universal_iff (f : Formula t l) :
    Satisfiable f ↔ accepts (encode f) :=
  (catalogue_iff f).trans (mask_iff _ _)

theorem fixed_width (f : Formula t l) :
    (encode f).size = 5*width (universal t)-3 ∧
    (encode f).size ≤ 6300 * (t+4*(2*t)^3+1)^2 := by
  have h := Physical.bit_count (grid (universal t) (present f))
  refine ⟨h,?_⟩
  have bound := quadratic_bits (fixed (universal t))
  rw [(explicit_size _).1] at bound
  have sz : count t (catalogue t).length + 2*(catalogue t).length + 1 =
      t+4*(2*t)^3+1 := by
    unfold count
    rw [capacity]
    omega
  rw [sz] at bound
  unfold encode
  rw [h]
  exact bound

end ThreeRows.Selection
