import Direct.CompareRecover

/-! Simultaneous additive estimates imply the two screening guarantees. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def chooseSide (j : I) (r : ℚ) (estimate : Pattern I → I × Bool → ℚ)
    (B : Pattern I) : Pattern I :=
  univ.filter fun p => p.1 ≠ j ∧ |estimate B p| ≤ r

/-- The numbers here use units of input counts.  The hypothesis
is the simultaneous estimation event. -/
def closeTo (t : DT I) (j : I) (r : ℚ) (estimate : Pattern I → I × Bool → ℚ) :=
  ∀ B : Pattern I, B.card + 1 ≤ uses j t → (∀ b, (j,b) ∉ B) →
    ∀ p : I × Bool, p.1 ≠ j →
      |estimate B p - ((misses (active t j B) p).card : ℚ)| ≤ r

theorem screen {t : DT I} {j : I} {r : ℚ} {h : ℕ}
    {estimate : Pattern I → I × Bool → ℚ} (tol : 2*r < (h:ℚ)+1)
    (evt : closeTo t j r estimate) :
    accurate t j h (chooseSide j r estimate) := by
  intro B k free
  constructor
  · intro i b ne fixed
    refine mem_filter.mpr ⟨mem_univ _,ne,?_⟩
    have empty : misses (active t j B) (i,b) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro x hx
      obtain ⟨v,u⟩ := mem_filter.mp hx
      exact u (fixed _ v)
    have u := evt B k free (i,b) ne
    simpa only [empty,card_empty,Nat.cast_zero,sub_zero] using u
  intro p hp
  obtain ⟨_,ne,small⟩ := mem_filter.mp hp
  have a := (abs_le.mp (evt B k free p ne)).1
  have b := (abs_le.mp small).2
  have v : ((misses (active t j B) p).card : ℚ) < (h:ℚ)+1 := by linarith
  have u : (misses (active t j B) p).card < h + 1 := by exact_mod_cast v
  exact Nat.le_of_lt_succ u

end Direct.Compare
