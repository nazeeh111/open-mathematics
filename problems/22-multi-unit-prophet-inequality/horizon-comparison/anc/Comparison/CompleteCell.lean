import Comparison.Copositive
import Comparison.Denominators

/-! Exactness of the integer test for one moving line and one
quadratic child. Coordinates here are left in the integer units. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500

variable {a b c d e f : ℤ}

theorem side_int (h : Side a b d) : side a b d = true := by
  rw [side,decide_eq_true_eq]
  unfold Side at h
  exact_mod_cast h

theorem pivot_int (h : hinge a b c d e f) : pivot a b c d e f = true := by
  rw [pivot,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by exact_mod_cast h.1,side_int (by simpa only [Int.cast_sub,Int.cast_mul] using h.2)⟩

theorem triangle_int (h : Triangle a b c d e f) : triangle a b c d e f = true := by
  simp only [triangle,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨side_int h.1,side_int h.2.1⟩,side_int h.2.2.1⟩,?_⟩
  rcases h.2.2.2 with p|p|p|p|p|p
  · left;left;left;left;exact_mod_cast p
  · left;left;left;right;left;exact_mod_cast p
  · left;left;left;right;right;exact_mod_cast p
  · exact Or.inl (Or.inl (Or.inr (pivot_int p)))
  · exact Or.inl (Or.inr (pivot_int p))
  exact Or.inr (pivot_int p)

theorem square_int (h : Square a b c d e f) : square a b c d e f = true := by
  rw [square,Bool.and_eq_true]
  refine ⟨triangle_int ?_,triangle_int ?_⟩
  · simpa only [Int.cast_add,Int.cast_sub] using h.1
  simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using h.2

def position (c : Block) (t : ℝ) := lerp c.a c.b t
def ordinate (c : Block) (t : ℝ) := (c.v.real 1).atPoint t
def excess (r c : Block) (t x : ℝ) :=
  ordinate r t+2*position r t*position c x-ordinate c x

theorem exact_test (r c : Block) :
    r.test c = true ↔ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      0 ≤ excess r c t x := by
  unfold Block.test
  rw [show ∀ a b c d e f : ℤ, square a b c d e f = true ↔ Square a b c d e f
    from fun _ _ _ _ _ _ => ⟨square_cast,square_int⟩]
  rw [Square.exact]
  refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun x =>
    forall_congr' fun _ => ?_
  apply iff_of_eq
  congr 1
  simp only [excess,ordinate,position,Three.real,Controls.atPoint,lerp,div_one,patch]
  push_cast
  ring

#print axioms exact_test
end
end Prophet58.Encounter.Wait.Integer
