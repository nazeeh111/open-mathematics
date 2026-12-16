import Normalize
import ShortGrid
import Balanced

/-! Sharp criterion at the grid bound. The count uses the short side directly,
so a common divisor or exact integral fit at a wall is unnecessary. -/
namespace PalletLoading.Acceptance

theorem full_short_grid {W H a b : ℕ} (ha : 0<a) (hab : a<b)
    (hw : 0<W/a) :
    RealPacks W H a b (W/a*(H/a)) ↔
      W/a*(H/a) ≤ (W%a/(b-a))*(H/a)+(H%a/(b-a))*(W/a) := by
  constructor
  · intro p
    have q := (Lines.short_axis_bound ha hab p).2 rfl
    rw [Nat.mul_comm (H/a) (W%a/(b-a)),Nat.mul_comm (W/a) (H%a/(b-a))] at q
    exact q
  · intro q
    apply Balanced.suffices_count hab hw
    rw [Nat.mul_comm (H/a) (W/a),Nat.mul_comm (H/a) (W%a/(b-a)),
      Nat.mul_comm (W/a) (H%a/(b-a))]
    exact q

theorem no_higher_count {W H a b n : ℕ} (ha : 0<a) (hab : a<b)
    (hn : W/a*(H/a)<n) : ¬RealPacks W H a b n := by
  intro p
  exact (not_lt_of_ge (Lines.short_axis_bound ha hab p).1) hn

example : RealPacks 7 7 3 4 4 :=
  (full_short_grid (W:=7) (H:=7) (a:=3) (b:=4)
      (by decide) (by decide) (by decide)).mpr (by decide)

example : ¬RealPacks 13 14 3 4 16 := by
  intro p
  have h := (full_short_grid (W:=13) (H:=14) (a:=3) (b:=4)
    (by decide) (by decide) (by decide)).mp p
  exact (by decide : ¬(13/3*(14/3) ≤ (13%3/(4-3))*(14/3)+(14%3/(4-3))*(13/3))) h

#print axioms full_short_grid
#print axioms no_higher_count

end PalletLoading.Acceptance
