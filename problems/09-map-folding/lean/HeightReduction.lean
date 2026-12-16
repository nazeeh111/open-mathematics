import RectangleLink
import ThreeRowReduction

/-! The height extension, in mountain and valley notation. The functions
below are queried only on internal segments of the given dimensions. -/
namespace ThreeRows.Rectangles

structure Labels where
  rows : Nat
  cols : Nat
  horizontalMountain : Nat → Nat → Bool
  verticalMountain : Nat → Nat → Bool

def convert (d : Nat → Nat → Bool) (r c : Nat) : Bool := ((r+c)%2 == 0) == d r c

theorem convert_twice (d : Nat → Nat → Bool) : convert (convert d) = d := by
  funext r c
  unfold convert
  cases ((r+c)%2 == 0) <;> cases d r c <;> rfl

def label (m : Sheet) : Labels :=
  ⟨m.height,m.width,convert m.south,convert m.east⟩

def arrows (v : Labels) : Sheet :=
  ⟨v.rows,v.cols,convert v.verticalMountain,convert v.horizontalMountain⟩

theorem arrows_label (m : Sheet) : arrows (label m) = m := by
  simp only [arrows,label,convert_twice]

def reduceHeight {t l : Nat} (φ : Stamps.Formula t l) (k : Nat) :=
  label (repeatRows (asSheet (ThreeRows.reduce φ)) k)

theorem height_size {t l : Nat} (φ : Stamps.Formula t l) (k : Nat) :
    (reduceHeight φ k).rows = 3+k ∧ (reduceHeight φ k).cols = ncols φ :=
  dimensions (asSheet (ThreeRows.reduce φ)) k

theorem height_reduction {t l : Nat} (φ : Stamps.Formula t l) (k : Nat) :
    Stamps.Satisfiable φ ↔ Foldable (arrows (reduceHeight φ k)) := by
  rw [reduceHeight,arrows_label]
  exact (three_row_reduction φ).trans
    ((sheet_equivalence _).symm.trans (extend_iff _ (show 0 < 3 by decide) k))

end ThreeRows.Rectangles
