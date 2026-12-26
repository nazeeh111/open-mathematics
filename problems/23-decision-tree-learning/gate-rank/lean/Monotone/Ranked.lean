import Monotone.ClassSum

/-! The shortlist argument uses an injection from current children to true
children. Prices and exact costs may both go down under this injection.
The two subsets in the definition of capacity need not be the same. -/
namespace CubeTree.Ranked
open Finset Reserve

variable {I J : Type} [Fintype I] [Fintype J]

open scoped Classical in
noncomputable def capacity (v w : J → ℕ) (s : ℕ) : Finset (Finset J) :=
  (univ : Finset J).powerset.filter fun B =>
    cost w B ≤ s ∧ ∃ D : Finset J, B.card ≤ D.card ∧ cost v D ≤ s

def competitors (W : I → ℕ) (A : Finset I) :=
  (univ : Finset I).powerset.filter fun B =>
    B.card = A.card ∧ cost W B ≤ cost W A

omit [Fintype I] [Fintype J] in
theorem inject_price (f : I → J) (hf : Function.Injective f)
    (u : J → ℕ) (U : I → ℕ) (h : ∀ i, u (f i) ≤ U i)
    [DecidableEq J] (A : Finset I) : cost u (A.image f) ≤ cost U A := by
  unfold cost
  rw [prod_image hf.injOn]
  exact ordered_cost A (fun i => u (f i)) U h

theorem rank_bound (f : I → J) (hf : Function.Injective f)
    (V W : I → ℕ) (v w : J → ℕ)
    (costs : ∀ i, v (f i) ≤ V i) (prices : ∀ i, w (f i) ≤ W i)
    (lower : ∀ i, W i ≤ V i) {s : ℕ} (A : Finset I)
    (paid : cost V A ≤ s) :
    (competitors W A).card ≤ (capacity v w s).card := by
  classical
  apply card_le_card_of_injOn (Finset.image f) _ (image_injective hf).injOn
  intro B hB
  obtain ⟨size,h⟩ := (mem_filter.mp hB).2
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,A.image f,?_,?_⟩
  · exact (inject_price f hf w W prices B).trans
      (h.trans ((ordered_cost A W V lower).trans paid))
  · rw [card_image_of_injective _ hf,card_image_of_injective _ hf,size]
  · exact (inject_price f hf v V costs A).trans paid

omit [Fintype I] in
theorem subset_cost (W : I → ℕ) (pos : ∀ i, 0 < W i)
    {A B : Finset I} (h : B ⊆ A) : cost W B ≤ cost W A := by
  classical
  have shift : 1 ≤ cost W (A \ B) := by
    simpa [cost] using ordered_cost (A \ B) (fun _ => 1) W pos
  have eq : cost W (A \ B) * cost W B = cost W A := by
    unfold cost
    exact prod_sdiff h
  rw [← eq]
  simpa using Nat.mul_le_mul_right (cost W B) shift

/-- A family retaining all sets with at most b competitors includes
every subset of a genuine path as soon as b reaches the hidden bound. -/
theorem survives (f : I → J) (hf : Function.Injective f)
    (V W : I → ℕ) (v w : J → ℕ) (pos : ∀ i, 0 < V i)
    (costs : ∀ i, v (f i) ≤ V i) (prices : ∀ i, w (f i) ≤ W i)
    (lower : ∀ i, W i ≤ V i) {s b : ℕ} (A : Finset I)
    (paid : cost V A ≤ s) (big : (capacity v w s).card ≤ b)
    (keep : Finset (Finset I))
    (take : ∀ B, (competitors W B).card ≤ b → B ∈ keep) :
    A.powerset ⊆ keep := by
  intro B h
  exact take B ((rank_bound f hf V W v w costs prices lower B
    ((subset_cost V pos (mem_powerset.mp h)).trans paid)).trans big)

omit [Fintype I] in
theorem safe_width (keep : Finset (Finset I)) (A : Finset I)
    (ok : A.powerset ⊆ keep) : 2^A.card ≤ keep.card := by
  rw [← card_powerset]
  exact card_le_card ok

end CubeTree.Ranked
