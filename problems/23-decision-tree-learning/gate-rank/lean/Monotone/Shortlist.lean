import Monotone.Ranked
import Monotone.Slot

/-! Combine the comparison and ranked-subset arguments. The conclusion
concerns the supports of actual paths of one logical separator. -/
namespace CubeTree.Slot
open Finset Ranked Reserve Cone

variable {I J K : Type} [DecidableEq I]

def visited (y : I → Bool) : Tree I → Finset I
| .leaf _ => ∅
| .ask i l r => insert i (if y i then visited y r else visited y l)

theorem insert_bound (w : I → ℕ) (pos : ∀ i, 0 < w i) (A : Finset I) (i : I) :
    cost w (insert i A) ≤ w i * cost w A := by
  by_cases h : i ∈ A
  · rw [insert_eq_of_mem h]
    simpa using Nat.mul_le_mul_right (cost w A) (show 1 ≤ w i from pos i)
  · unfold cost
    rw [prod_insert h]

theorem path (w : I → ℕ) (pos : ∀ i, 0 < w i) (y : I → Bool) (t : Tree I) :
    cost w (visited y t) ≤ fee w t := by
  induction t with
  | leaf => simp [visited,cost,fee]
  | ask i l r left right =>
    rw [visited,fee]
    apply (insert_bound w pos _ i).trans
    apply Nat.mul_le_mul_left
    split
    · exact right.trans (le_max_right _ _)
    · exact left.trans (le_max_left _ _)

/-- A single logical separator works simultaneously for every input.
The shortlist may break equal-cost ties arbitrarily. -/
theorem shortlist [Fintype I] [Fintype K]
    (Q : Partial I) (F : I → Partial J) (t : Tree (I × J))
    (ok : raw Q F t) (adm : ∀ i, fits (F i)) (live : ∀ i, 0 < v (F i))
    (f : I → K) (hf : Function.Injective f)
    (W : I → ℕ) (u w : K → ℕ)
    (costs : ∀ i, u (f i) ≤ v (F i)) (prices : ∀ i, w (f i) ≤ W i)
    (lowerPrice : ∀ i, W i ≤ v (F i))
    {s b : ℕ} (size : max 1 t.cherries ≤ s) (big : (capacity u w s).card ≤ b)
    (keep : Finset (Finset I))
    (take : ∀ B, (competitors W B).card ≤ b → B ∈ keep) :
    ∃ q : Tree I, agrees Q q ∧ ∀ y, (visited y q).powerset ⊆ keep := by
  obtain ⟨q,hq,h⟩ := separator Q F t ok adm live
  refine ⟨q,hq,fun y => ?_⟩
  have paid := (path (fun i => v (F i)) live y q).trans (h.trans size)
  exact survives f hf (fun i => v (F i)) W u w live costs prices lowerPrice
    (visited y q) paid big keep take

omit [DecidableEq I] in
/-- All positions used by a function are visible if constraints depending
only on the visible positions are valid on all completions and total. -/
theorem mentioned (g : (I → Bool) → Bool) (M : Set I) (P : Partial I)
    (total : ∀ x, ∃ b, P x b)
    (forces : ∀ x y b, P x b → (∀ i ∈ M, x i = y i) → g y = b)
    (i : I) (x y : I → Bool) (same : ∀ j, j ≠ i → x j = y j)
    (active : g x ≠ g y) : i ∈ M := by
  by_contra miss
  obtain ⟨b,h⟩ := total x
  have hx := forces x x b h (fun _ _ => rfl)
  have hy := forces x y b h fun j hj => same j (fun e => miss (e ▸ hj))
  exact active (hx.trans hy.symm)

end CubeTree.Slot
