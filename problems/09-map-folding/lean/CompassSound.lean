import StripVisits
import PlacedFold

/-! From the balanced interval test on a doubled compass walk to
a single strict order of both paper rows. -/
namespace Morgan.Comb
open ThreeRows.Rectangles

theorem sound {m : Sheet} {v : Strip} {k : Nat}
    (g : Agrees m v) (a : Anchor v k)
    (h : Sweep.Accept (layout v k) 0 v.len 0) : Foldable m := by
  apply physical g (full_cover a)
  rw [whole_size]
  exact h

#print axioms sound
end Morgan.Comb
