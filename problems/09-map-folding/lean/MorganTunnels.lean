import RowExtension

/-! Physical constraints at a consecutive pair of tunnels. -/
namespace ThreeRows.Rectangles
namespace Tunnels

def lo (a b : Nat) (x : Bool) := if x then a else b
def hi (a b : Nat) (x : Bool) := if x then b else a

def separate (a b c d : Nat) (x y : Bool) :=
  ¬ (lo a b x < lo c d y ∧ lo c d y < hi a b x ∧ hi a b x < hi c d y)

def four (a b c d : Nat) (x y z t : Bool) : Prop :=
  (x ≠ y ∧ z = t ∧
    ((z = true ∧ hi a b x < lo c d y) ∨ (z = false ∧ hi c d y < lo a b x))) ∨
  (x = y ∧ z ≠ t ∧
    ((z = x ∧ lo a b x < lo c d y ∧ hi c d y < hi a b x) ∨
     (z ≠ x ∧ lo c d y < lo a b x ∧ hi a b x < hi c d y)))

private theorem shape (a b c d : Nat) (x y z t : Bool)
    (ab : lo a b x < hi a b x) (cd : lo c d y < hi c d y)
    (ac : lo a c z < hi a c z) (bd : lo b d t < hi b d t)
    (ad : a ≠ d) (bc : b ≠ c)
    (u : separate a b c d x y) (v : separate c d a b y x)
    (s : separate a c b d z t) (q : separate b d a c t z) :
    four a b c d x y z t := by
  cases x <;> cases y <;> cases z <;> cases t <;>
    simp [four,separate,lo,hi] at * <;> omega

private theorem valueLo (w : Layers) (a b : Point) (x : Bool) :
    w (early a b x) = lo (w a) (w b) x := by cases x <;> rfl
private theorem valueHi (w : Layers) (a b : Point) (x : Bool) :
    w (late a b x) = hi (w a) (w b) x := by cases x <;> rfl

theorem adjacent {m : Sheet} {w : Layers} (h : Valid m w)
    (rows : m.height = 2) (i : Nat) (col : i+1 < m.width) :
    four (w ⟨0,i⟩) (w ⟨1,i⟩) (w ⟨0,i+1⟩) (w ⟨1,i+1⟩)
      (m.south 0 i) (m.south 0 (i+1)) (m.east 0 i) (m.east 1 i) := by
  have x := Edge.down (m := m) (r := 0) (c := i) (by omega) (by omega)
  have y := Edge.down (m := m) (r := 0) (by omega) col
  have z := Edge.across (m := m) (r := 0) (by omega) col
  have t := Edge.across (m := m) (r := 1) (by omega) col
  have distinct (r s j k : Nat) (a : r < 2) (b : s < 2)
      (c : j < m.width) (d : k < m.width) (ne : r ≠ s) :
      w ⟨r,j⟩ ≠ w ⟨s,k⟩ := by
    intro e
    have f := h.unique _ _ ⟨show r < m.height by omega,c⟩ ⟨show s < m.height by omega,d⟩ e
    exact ne (congrArg Point.row f)
  apply shape
  · simpa only [valueLo,valueHi] using h.rises _ _ _ x
  · simpa only [valueLo,valueHi] using h.rises _ _ _ y
  · simpa only [valueLo,valueHi] using h.rises _ _ _ z
  · simpa only [valueLo,valueHi] using h.rises _ _ _ t
  · exact distinct _ _ _ _ (by decide) (by decide) (by omega) col (by decide)
  · exact distinct _ _ _ _ (by decide) (by decide) (by omega) col (by decide)
  · simpa only [valueLo,valueHi,separate] using h.pages _ _ _ _ _ x y
  · simpa only [valueLo,valueHi,separate] using h.pages _ _ _ _ _ y x
  · simpa only [valueLo,valueHi,separate] using h.pages _ _ _ _ _ z t
  · simpa only [valueLo,valueHi,separate] using h.pages _ _ _ _ _ t z

#print axioms adjacent
end Tunnels
end ThreeRows.Rectangles
