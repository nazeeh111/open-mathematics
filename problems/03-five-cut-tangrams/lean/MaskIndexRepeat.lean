import MaskIndex
import RepeatFilter

namespace Tangrams.MaskIndex
open Upper MateBounds Greedy

theorem mate_size_le_eleven {α : Type} {code : α → Nat → Nat} {decode : Nat → Nat}
    (buckets : RepeatFilter.PhaseBuckets code decode) (a b : α) (different : a ≠ b)
    {start length pos k : Nat} (total : start + length ≤ 512) (cutoff : length ≤ 180)
    (mate : HasMate (ReadWindow code a b 0) start length pos k) : k ≤ 11 := by
  by_cases short : k ≤ 11
  · exact short
  exfalso
  have shortened := hasMate_shorten (k := 12) (by decide) (by omega) mate
  have separate := RepeatFilter.separation_of_phaseBuckets buckets a b different
  obtain ⟨_, inRange, q, qFit, order, equal⟩ := shortened
  rcases order with left | right
  · exact separate (start+pos) (start+q) (by omega) (by omega) (by omega) equal
  · exact separate (start+q) (start+pos) (by omega) (by omega) (by omega)
      (fun j hj => (equal j hj).symm)

end Tangrams.MaskIndex
