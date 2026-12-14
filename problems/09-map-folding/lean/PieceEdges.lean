import ColumnLengths

/-!
The internal page lists of each type of piece consist of exactly the
prescribed grid edges, with each direction chosen consistently. This
small check does not quantify over solutions.
-/
namespace ThreeRows.Columns
open Lift Shape Transmission

def adj (w : Nat) (d : Shape) (a b p : Nat) :=
  (b = a+1 ∧ a%w+1 < w ∧ p = (parity d + a%w)%2) ∨
  (b = a+w ∧ a < 2*w ∧ p = 2 + a/w)

instance (w d a b p) : Decidable (adj w d a b p) := by unfold adj; infer_instance

def covers (E : List Arrow) (a b p : Nat) :=
  (⟨a,b,p⟩ : Arrow) ∈ E ∨ (⟨b,a,p⟩ : Arrow) ∈ E

instance (E a b p) : Decidable (covers E a b p) := by unfold covers; infer_instance

def localSpec (w : Nat) (d : Shape) (E : List Arrow) :=
  (∀ e ∈ E, e.a < 3*w ∧ e.b < 3*w ∧ (⟨e.b,e.a,e.page⟩ : Arrow) ∉ E ∧
    (adj w d e.a e.b e.page ∨ adj w d e.b e.a e.page)) ∧
  (∀ r < 2, ∀ c < w, covers E (r*w+c) ((r+1)*w+c) (2+r)) ∧
  (∀ r < 3, ∀ c < w-1, covers E (r*w+c) (r*w+(c+1)) ((parity d+c)%2))

instance (w d E) : Decidable (localSpec w d E) := by unfold localSpec; infer_instance

set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem local_piece (q : Piece) : localSpec (width q) (shape q) (edges q) := by
  cases q <;> decide +kernel

theorem geometry (f : Program) (s i : Nat) :
    localSpec (widthAt f s i) (style f s) (internal f s i) := by
  let r := fun _ : Nat => 0
  rw [width_piece f r,in_piece f r,← choose_shape f r s i]
  exact local_piece _

end ThreeRows.Columns
