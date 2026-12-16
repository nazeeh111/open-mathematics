import GridSegments

/-! Parity of the forward arrows in the block table, including the
two outer columns used at a join. These checks are independent of
the existence of any order. -/
namespace ThreeRows.BlockParity
open Columns Lift Transmission Shape

def southBit (w : Nat) (E : List Arrow) (r a : Nat) : Bool :=
  decide ((⟨a,a+w,2+r⟩ : Arrow) ∈ E)

def interior (w : Nat) (E : List Arrow) :=
  ∀ e ∈ E, e.page < 2 → e.a/w < 2 →
    ((⟨e.a+w,e.b+w,e.page⟩ : Arrow) ∈ E ↔
      southBit w E (e.a/w) e.a ≠ southBit w E (e.a/w) e.b)

instance (w E) : Decidable (interior w E) := by
  unfold interior; infer_instance

def tips (w : Nat) (E : List Arrow) (d : Shape) :=
  ∀ r < 2, southBit w E r (r*w) = (d == up) ∧
    southBit w E r (r*w + (w-1)) = (d != down)

instance (w E d) : Decidable (tips w E d) := by
  unfold tips; infer_instance

set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

theorem internal_piece (q : Piece) : interior (width q) (edges q) := by
  cases q <;> decide +kernel

theorem tips_piece (q : Piece) : tips (width q) (edges q) (shape q) := by
  cases q <;> decide +kernel

theorem checked (f : Program) (s i : Nat) :
    interior (widthAt f s i) (internal f s i) ∧
    tips (widthAt f s i) (internal f s i) (style f s) := by
  let r := fun _ : Nat => 0
  rw [width_piece f r,in_piece f r,← choose_shape f r s i]
  exact ⟨internal_piece _,tips_piece _⟩

end ThreeRows.BlockParity
