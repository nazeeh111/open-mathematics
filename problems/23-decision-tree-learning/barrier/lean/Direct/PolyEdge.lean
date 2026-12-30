import Direct.PolyStrict

/-! The certificate bounds the mass of uncovered pivotal pairs.
The two rows need only force their answers. Minimality is unnecessary. -/

open Finset Direct.PolyFlip
noncomputable section
namespace Direct.PolySign

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
  {P : J → (I → Bool) → ℝ} {d : ℕ}

/-- A function determined by the sign vector and some exceptional bits X
admits a fractional cover of the pairs with direction outside X. -/
theorem cover_pairs (hd : 1 ≤ d) (hp : ∀ j, DegreeLE d (P j))
    (f : (I → Bool) → Bool) (X : Finset I)
    (reads : ∀ u v, (∀ i ∈ X, u i = v i) → signs P u = signs P v → f u = f v) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ≤ degreeFee d * (d : ℝ)^(d+1) * (Fintype.card J : ℝ)^(d+2) ∧
      ∀ A B : Finset I, ∀ i ∉ X, A ∩ B = {i} →
        (∀ u : I → Bool, (∀ j ∈ A, u j = true) → f u = true) →
        (∀ u : I → Bool, (∀ j ∈ B, u j = false) → f u = false) →
        1 ≤ ∑ j ∈ A ∪ B, w j := by
  obtain ⟨x, _, w, hw, cost, protect⟩ := sign_map hd hp id ∅ (fun _ => false)
  refine ⟨w, hw, cost, ?_⟩
  intro A B i hi meet pos neg
  let a (j : I) := if j ∈ A then true else if j ∈ B then false else x j
  let b (j : I) := if j ∈ B then false else if j ∈ A then true else x j
  have eq (j) (hj : j ∈ X) : a j = b j := by
    have no (l : j ∈ A) (r : j ∈ B) : False := by
      have h := mem_inter.mpr ⟨l, r⟩
      rw [meet, mem_singleton] at h
      exact hi (h ▸ hj)
    by_cases l : j ∈ A
    · have off : j ∉ B := no l
      simp [a, b, l, off]
    · simp [a, b, l]
  have diff : signs P a ≠ signs P b := by
    intro h
    have e := reads a b eq h
    rw [pos a (fun _ hj => if_pos hj), neg b (fun _ hj => if_pos hj)] at e
    contradiction
  have hit (u : I → Bool) (ne : signs P u ≠ signs P x)
      (outside : ∀ j, j ∉ A → j ∉ B → u j = x j) : 1 ≤ ∑ j ∈ A ∪ B, w j := by
    have bound := protect u (fun _ h => (not_mem_empty _ h).elim) ne
    refine bound.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw j))
    intro j hj
    exact Classical.byContradiction fun h =>
      (mem_filter.mp hj).2 (outside j (fun l => h (mem_union_left _ l))
        (fun r => h (mem_union_right _ r)))
  by_cases aeq : signs P a = signs P x
  · exact hit b (fun beq => diff (aeq.trans beq.symm)) (fun j l r => by simp [b, l, r])
  · exact hit a aeq (fun j l r => by simp [a, l, r])

/-- Double counting gives the incidence conclusion for any nonnegative
mass on a finite list of sets of weight at least one. -/
theorem frequent {R : Type} [Fintype R] {B c : ℝ} (hc : 0 ≤ c)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (cost : (∑ i, w i) ≤ B)
    (A : R → Finset I) (m : R → ℝ) (hm : ∀ r, 0 ≤ m r)
    (hit : ∀ r, 1 ≤ ∑ i ∈ A r, w i) (total : B * c < ∑ r, m r) :
    ∃ i, c < ∑ r ∈ univ.filter (fun r => i ∈ A r), m r := by
  by_contra! low
  apply (not_le_of_gt total)
  calc
    _ ≤ ∑ r, (∑ i ∈ A r, w i) * m r :=
      sum_le_sum fun r _ => le_mul_of_one_le_left (hm r) (hit r)
    _ = ∑ i, w i * ∑ r ∈ univ.filter (fun r => i ∈ A r), m r := by
      simp only [sum_mul, sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm (s := univ) (t := univ) (f := fun i r => if i ∈ A r then w i * m r else 0)]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter]
      simp
    _ ≤ ∑ i, w i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (low i) (hw i)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right cost hc

end Direct.PolySign
