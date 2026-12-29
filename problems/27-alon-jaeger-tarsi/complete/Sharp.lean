import Low
import Consequences

/-!
# Exact minima in the first four dimensions

The ordinary bounds in dimensions three and four use the direct
incidence estimates in Low. The other six follow from the grid
bounds. Blocks gives equality in all eight inequalities.
-/

noncomputable section
namespace AJT.Blocks
attribute [local instance] AJT.WangYang.primeFive
open scoped Classical

/-- Attainment and the universal lower bound before deletion. -/
def OrdinaryMin (n p : ℕ) : Prop :=
  (∃ r, Attains n p r) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n →
    ∀ A : Matrix I I (ZMod 5), IsUnit A.det → ∀ a b,
      p ≤ Nat.card {x // passes A a b x}

/-- Attainment and the universal lower bound after any proper hyperplane is removed. -/
def ExtraMin (n r : ℕ) : Prop :=
  (∃ p, Attains n p r) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n →
    ∀ A : Matrix I I (ZMod 5), IsUnit A.det → ∀ a b v, v ≠ 0 → ∀ c,
      r ≤ Nat.card {x // outside A a b v c x}

private theorem ordinary {n p r : ℕ} (e : Attains n p r)
    (h : p ≤ 4 ^ (2*n / 3) * (2*n % 3 + 1)) : OrdinaryMin n p := by
  refine ⟨⟨r,e⟩, ?_⟩
  intro I _ _ hn A hA a b
  have hc := (le_max_right _ _).trans (Graded.matrix_count A hA a b)
  rw [hn] at hc
  change p ≤ Nat.card (Graded.witnesses A a b)
  rw [Nat.card_eq_fintype_card]
  exact h.trans hc

private theorem extra {n p r : ℕ} (e : Attains n p r)
    (h : r ≤ 4 ^ ((2*n - 1) / 3) * ((2*n - 1) % 3 + 1)) : ExtraMin n r := by
  refine ⟨⟨p,e⟩, ?_⟩
  intro I _ _ hn A hA a b v hv c
  have hc := Graded.matrix_count_extra A hA a b v hv c
  rw [hn] at hc
  change r ≤ Nat.card {x : I → ZMod 5 // x ∈ Graded.witnesses A a b ∧ ∑ i, v i * x i ≠ c}
  rw [Nat.card_eq_fintype_card]
  exact h.trans hc

theorem sharp :
    OrdinaryMin 1 3 ∧ OrdinaryMin 2 8 ∧ OrdinaryMin 3 24 ∧ OrdinaryMin 4 64 ∧
    ExtraMin 1 2 ∧ ExtraMin 2 4 ∧ ExtraMin 3 12 ∧ ExtraMin 4 32 :=
  ⟨ordinary singleton (by decide), ordinary pair (by decide),
   ⟨⟨12,odd 0⟩, fun _ _ _ n A hA a b => lower_three A a b n hA⟩,
   ⟨⟨32,even 1⟩, fun _ _ _ n A hA a b => lower_four A a b n hA⟩,
   extra singleton (by decide), extra pair (by decide),
   extra (odd 0) (by decide), extra (even 1) (by decide)⟩

#print axioms sharp
end AJT.Blocks
end
