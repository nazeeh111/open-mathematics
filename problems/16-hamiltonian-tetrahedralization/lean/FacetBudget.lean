import Std

namespace FacetBudget

/-- Sum a natural-valued function over an explicitly listed finite family. -/
def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_mono (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem total_add (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; omega

theorem total_zero (xs : List α) : total (fun _ : α => 0) xs = 0 := by
  induction xs <;> simp_all [total]

theorem transpose (facets : List α) (edges : List β) (gain : α → β → Nat) :
    total (fun f => total (gain f) edges) facets =
      total (fun e => total (fun f => gain f e) facets) edges := by
  induction facets with
  | nil => simp [total, total_zero]
  | cons f fs ih =>
    simp only [total, total_add, ih]

theorem capacity_dominates (facets : List α) (chosen : List β)
    (demand : α → Nat) (gain : α → β → Nat)
    (localCover : ∀ f ∈ facets, demand f ≤ total (gain f) chosen) :
    total demand facets ≤ total (fun e => total (fun f => gain f e) facets) chosen := by
  rw [← transpose]
  exact total_mono facets _ _ localCover

theorem total_sublist (f : α → Nat) {xs ys : List α} (sub : xs.Sublist ys) :
    total f xs ≤ total f ys := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => simp only [total]; omega
  | cons₂ x _ ih => exact Nat.add_le_add_left ih (f x)

/-- A threshold gives a uniform upper bound on the total score of any k records.
At the kth largest score this bound equals the sum of the k largest scores. -/
theorem capacity_bound (allEdges chosen : List β) (capacity : β → Nat)
    (k threshold : Nat) (sub : chosen.Sublist allEdges) (size : chosen.length ≤ k) :
    total capacity chosen ≤ k * threshold +
      total (fun e => capacity e - threshold) allEdges := by
  have individual : total capacity chosen ≤ chosen.length * threshold +
      total (fun e => capacity e - threshold) chosen := by
    clear sub size
    induction chosen with
    | nil => simp [total]
    | cons e es ih =>
      simp only [total, List.length_cons, Nat.succ_mul]
      omega
  have bound := total_sublist (fun e => capacity e - threshold) sub
  have count := Nat.mul_le_mul_right threshold size
  omega

/-- No chosen list of at most k distinct edge records can cover all facet demands
when the supplied threshold certificate passes the strict global test.
Sublist represents choosing a subset in the order of the candidate list. -/
theorem exclusion (facets : List α) (allEdges chosen : List β)
    (demand : α → Nat) (gain : α → β → Nat) (k threshold : Nat)
    (sub : chosen.Sublist allEdges) (size : chosen.length ≤ k)
    (certificate : k * threshold +
      total (fun e => total (fun f => gain f e) facets - threshold) allEdges <
      total demand facets) :
    ¬ (∀ f ∈ facets, demand f ≤ total (gain f) chosen) := by
  intro cover
  have lo := capacity_dominates facets chosen demand gain cover
  have hi := capacity_bound allEdges chosen (fun e => total (fun f => gain f e) facets)
    k threshold sub size
  exact (Nat.not_lt_of_ge (Nat.le_trans lo hi)) certificate

/-- Every facet needs one fourth vertex whose missing spokes all occur among
the added edges. Each spoke list uses the candidate-edge order. -/
theorem no_apex_cover (facets : List α) (allEdges chosen : List β)
    (apices : α → List γ) (spokes : α → γ → List β)
    (demand : α → Nat) (gain : α → β → Nat) (k threshold : Nat)
    (conservation : ∀ f ∈ facets, ∀ x ∈ apices f,
      total (gain f) (spokes f x) = demand f)
    (sub : chosen.Sublist allEdges) (size : chosen.length ≤ k)
    (certificate : k * threshold +
      total (fun e => total (fun f => gain f e) facets - threshold) allEdges <
      total demand facets) :
    ¬ (∀ f ∈ facets, ∃ x ∈ apices f, (spokes f x).Sublist chosen) := by
  intro covered
  apply exclusion facets allEdges chosen demand gain k threshold sub size certificate
  intro f hf
  obtain ⟨x, hx, included⟩ := covered f hf
  rw [← conservation f hf x hx]
  exact total_sublist (gain f) included

#print axioms capacity_dominates
#print axioms exclusion
#print axioms no_apex_cover

end FacetBudget
