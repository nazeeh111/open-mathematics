import Cubic.Facts

/-!
Vertex conditioning on a fixed vertex type. Swap the spin at the conditioned
vertex with an independent spin of unit total mass. The incident interactions
then appear exactly once in the tilted measures of its neighbors.
-/

noncomputable section

namespace Cubic

open Finset Function

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
variable {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ}

namespace Normalization

private lemma with_dummy (hp : ∑ i, μ i = 1) (w : V) (p : (V → S) → ℝ) :
    ∑ f, p f = ∑ x, ∑ f, μ (f w) * p (update f w x) := by
  let swapAt : S × (V → S) → S × (V → S) := fun z => (z.2 w, update z.2 w z.1)
  have hinv : Involutive swapAt := by
    rintro ⟨x, f⟩
    simp [swapAt]
  let e : S × (V → S) ≃ S × (V → S) := ⟨swapAt, swapAt, hinv, hinv⟩
  let F := fun z : S × (V → S) => μ z.1 * p z.2
  calc
    _ = ∑ z, F z := by
      rw [Fintype.sum_prod_type]
      simp only [F, ← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul]
    _ = ∑ z, F (e z) := (e.sum_comp F).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

omit [Fintype S] in
private lemma incident_product (he : E.Simple) (hs : ∀ i j, W i j = W j i)
    (w : V) (x : S) (f : V → S) :
    ∏ e ∈ E.inc w, W (update f w x e.1) (update f w x e.2) =
      ∏ v ∈ univ.erase w, if E.Adj w v then W x (f v) else 1 := by
  have hrow (e : V × V) (h : e ∈ E.inc w) :
      W (update f w x e.1) (update f w x e.2) = W x (f (Edges.other w e)) := by
    rcases e with ⟨u,v⟩
    obtain ⟨huv, hw⟩ := mem_filter.mp h
    have hne : u ≠ v := (he _ huv).1
    change u = w ∨ v = w at hw
    rcases hw with rfl | rfl
    · simp [Edges.other, hne.symm, update_of_ne]
    · simp [Edges.other, hne, update_of_ne, hs (f u) x]
  have hn : (univ.erase w).filter (E.Adj w) = E.nbr w := by
    ext v
    simp only [mem_filter, mem_erase, mem_univ, and_true, Edges.mem_nbr]
    exact ⟨And.right, fun h => ⟨(h.ne he).symm, h⟩⟩
  rw [prod_congr rfl hrow, ← Finset.prod_filter (E.Adj w) (fun v => W x (f v)), hn]
  exact Edges.prod_inc he w (fun v => W x (f v))

omit [Fintype S] in
private lemma updated_edges (he : E.Simple) (hs : ∀ i j, W i j = W j i)
    (w : V) (x : S) (f : V → S) :
    ∏ e ∈ E, W (update f w x e.1) (update f w x e.2) =
      (∏ v ∈ univ.erase w, if E.Adj w v then W x (f v) else 1) *
      ∏ e ∈ E.drop w, W (f e.1) (f e.2) := by
  have hd : E.filter (fun e => ¬ (e.1 = w ∨ e.2 = w)) = E.drop w := by
    ext e
    simp [Edges.drop, not_or]
  rw [← prod_filter_mul_prod_filter_not E (fun e => e.1 = w ∨ e.2 = w), hd]
  congr 1
  · exact incident_product he hs w x f
  · refine prod_congr rfl fun e h => ?_
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp h
    rw [update_of_ne h₁, update_of_ne h₂]

omit [Fintype S] in
private lemma updated_masses (m : V → S → ℝ) (w : V) (x : S) (f : V → S) :
    ∏ v, m v (update f w x v) = m w x * ∏ v ∈ univ.erase w, m v (f v) := by
  rw [← mul_prod_erase univ _ (mem_univ w), update_self]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  rw [update_of_ne (mem_erase.mp hv).1]

omit [Fintype S] in
private lemma after_masses (E : Edges V) (W : Matrix S S ℝ) (μ : S → ℝ)
    (m : V → S → ℝ) (w : V) (x : S) (f : V → S) :
    ∏ v, after E W μ m w x v (f v) = μ (f w) *
      ((∏ v ∈ univ.erase w, m v (f v)) *
       ∏ v ∈ univ.erase w, if E.Adj w v then W x (f v) else 1) := by
  have hw : after E W μ m w x w (f w) = μ (f w) := by simp [after]
  rw [← mul_prod_erase univ _ (mem_univ w), hw, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  have hne := (mem_erase.mp hv).1
  by_cases h : E.Adj w v <;> simp [after, hne, h, tilt]

end Normalization

/-- Fix the spin at w and absorb each incident interaction into the
neighboring measure. The new isolated vertex has total mass one. -/
theorem part_drop (he : E.Simple) (hs : ∀ i j, W i j = W j i) (hp : ∑ i, μ i = 1)
    (m : V → S → ℝ) (w : V) :
    part E W m = ∑ x, m w x * part (E.drop w) W (after E W μ m w x) := by
  unfold part
  rw [Normalization.with_dummy hp w]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Normalization.updated_masses, Normalization.updated_edges he hs,
    Normalization.after_masses]
  ring

end Cubic
