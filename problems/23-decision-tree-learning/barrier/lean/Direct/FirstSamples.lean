import Direct.FirstCap

/-! Capped first-match counts by restriction to selected sample points. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {U V : Type} [Fintype U] [Fintype V] {n m d : ℕ} {x : U → Point n}

def Order.onSet (o : Order x d) (f : V → U) : Order (x ∘ f) d where
  pos := o.pos
  neg := o.neg
  rule := o.rule ∘ f
  width := o.width
  success u := o.success (f u)
  first u := o.first (f u)

/-- Sum of the cell sizes after truncating each to m. -/
def capped (o : Order x d) (J : Finset ℕ) (m : ℕ) :=
  ∑ i ∈ J, min (region o i).card m

/-- An injective sampling of points, with any subset of the rule
indices counted. In particular one can take the entire Boolean cube. -/
theorem cap (distinct : Function.Injective x) (o : Order x d)
    (J : Finset ℕ) (bound : m ≤ 2^n) : capped o J m ≤ limit n d m := by
  have choice : ∀ i, ∃ B ⊆ region o i, B.card = min (region o i).card m := by
    intro i
    exact exists_subset_card_eq (min_le_left _ _)
  choose B sub size using choice
  have sep : (J : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro u hi hj
    exact ne ((mem_region.mp (sub i hi)).symm.trans (mem_region.mp (sub j hj)))
  let T := J.biUnion B
  have count : Fintype.card ↥T = capped o J m := by
    unfold T
    rw [Fintype.card_coe,card_biUnion sep,capped]
    exact sum_congr rfl fun i _ => size i
  rw [← count]
  apply sparse (distinct.comp (Subtype.val_injective (p := fun u => u ∈ T)))
    (o.onSet Subtype.val) bound
  intro i
  calc
    _ ≤ (B i).card := by
      refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro u hu
      have here := mem_region.mp hu
      change o.rule u.val = i at here
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp u.property
      have eq := (mem_region.mp (sub j hj)).symm.trans here
      exact eq ▸ hj
    _ ≤ _ := by rw [size]; exact min_le_right _ _

end Direct.First
