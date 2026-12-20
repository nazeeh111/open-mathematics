import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! Extension of the two mixed sums through an arbitrary crossing layer.
The incidence maps of the two halves can have different fibres. -/
namespace IrvingLeather.Crossing
open Finset
noncomputable section
open scoped Classical
variable {A B E : Type} [Fintype A] [Fintype B]

def mixed (α : Type) [Fintype α] : Finset (Finset α) :=
  univ.filter fun S => S ≠ ∅ ∧ S ≠ univ

def lines (f : A → E) (S : Finset E) : Finset A :=
  univ.filter fun a => f a ∈ S

@[simp] lemma lines_mem (f : A → E) (S : Finset E) (a : A) :
    a ∈ lines f S ↔ f a ∈ S := by simp [lines]

theorem lines_injective {f : A → E} (hf : Function.Surjective f) :
    Function.Injective (lines f) := by
  intro S T e
  ext x
  obtain ⟨a,rfl⟩ := hf x
  rw [← lines_mem, ← lines_mem, e]

variable [Fintype E]

theorem lines_mixed {f : A → E} (hf : Function.Surjective f)
    {S : Finset E} (h : S ∈ mixed E) : lines f S ∈ mixed A := by
  obtain ⟨_,h0,h1⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · exact fun e => h0 (lines_injective hf (e.trans (by ext a; simp)))
  · exact fun e => h1 (lines_injective hf (e.trans (by ext a; simp)))

theorem extend_square {f : A → E} (hf : Function.Surjective f) (F : Finset A → ℚ) :
    ∑ S ∈ mixed E, F (lines f S)^2 ≤ ∑ T ∈ mixed A, F T ^ 2 := by
  have h : (mixed E).image (lines f) ⊆ mixed A := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact lines_mixed hf hs
  rw [← sum_image (f := fun T => F T ^ 2) (lines_injective hf).injOn]
  exact sum_le_sum_of_subset_of_nonneg h (fun t _ _ => sq_nonneg (F t))

/-- Taking F and G to be the products of the earlier and reversed
later boundary counts gives the estimate for the two halves. -/
theorem separate {f : A → E} {g : B → E} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (F : Finset A → ℚ) (G : Finset B → ℚ) :
    2 * (∑ S ∈ mixed E, F (lines f S) * G (lines g S)) ≤
      (∑ S ∈ mixed A, F S ^ 2) + (∑ S ∈ mixed B, G S ^ 2) := by
  refine le_trans ?_ (add_le_add (extend_square hf F) (extend_square hg G))
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun S _ => by
    linarith only [sq_nonneg (F (lines f S) - G (lines g S))]

#print axioms lines_injective
#print axioms lines_mixed
#print axioms separate
end
end IrvingLeather.Crossing
