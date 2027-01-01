import Direct.RepeatFlowExistence
import Mathlib.Data.Fintype.Powerset

/-!
# Keeping the sources containing one coordinate

For a balanced flow on the Boolean lattice, keep only sources containing
`i` and multiply their weights by `c`. The new output is constant on pairs
that differ only at `i`. On the upper layer it is between `c/2` and `c`
times the original output. In particular, tripling gives factors 3/2 and 3.
-/

open Finset
noncomputable section
namespace Direct.Repetition.Flow

variable {X : Type*} [Fintype X] {c : ℝ}

theorem marginal_scale (f : X → X → ℝ) (c : ℝ) (u : X) :
    marginal (fun s v => c * f s v) u = c * marginal f u := by
  unfold marginal
  rw [mul_sum]

variable [Preorder X] {w : X → ℝ} {f : X → X → ℝ}

theorem Balanced.scale (hf : Balanced w f) (hc : 0 ≤ c) :
    Balanced (fun s => c * w s) (fun s u => c * f s u) := by
  have hp {s u : X} (h : 0 < c * f s u) : 0 < f s u :=
    lt_of_not_ge fun hn => not_le_of_gt h (mul_nonpos_of_nonneg_of_nonpos hc hn)
  refine ⟨⟨fun s u => mul_nonneg hc (hf.nonneg s u), fun h => hf.down (hp h), ?_⟩, ?_, ?_⟩
  · intro s
    rw [← mul_sum, hf.row]
  · intro u v huv
    rw [marginal_scale, marginal_scale]
    exact mul_le_mul_of_nonneg_left (hf.antitone huv) hc
  · intro s u hu
    rw [marginal_scale, marginal_scale, hf.level (hp hu)]

/-- Copy the column at `p u` to `u`. If the image of `p` is upward closed
and fixed by `p`, every source of a copied edge is fixed as well. -/
theorem Balanced.copy_columns (hf : Balanced w f) (p : X → X)
    (hm : Monotone p) (he : ∀ u, u ≤ p u) (hfix : ∀ s u, p u ≤ s → p s = s) :
    Balanced (fun s => ∑ u, f s (p u)) (fun s u => f s (p u)) := by
  refine ⟨⟨fun s u => hf.nonneg s (p u), ?_, fun _ => rfl⟩, ?_, ?_⟩
  · intro s u h
    exact (he u).trans (hf.down h)
  · intro u v huv
    exact hf.antitone (hm huv)
  · intro s u h
    change marginal f (p u) = marginal f (p s)
    rw [hfix s u (hf.down h), hf.level h]

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Each upper column has exactly two preimages under insertion. -/
theorem sum_insert (i : I) (a : Finset I → ℝ) :
    ∑ u : Finset I, a (insert i u) = 2 * ∑ u, if i ∈ u then a u else 0 := by
  let t (u : Finset I) := if i ∈ u then u.erase i else insert i u
  have ht : Function.Involutive t := by
    intro u
    by_cases hu : i ∈ u
    · simp [t, hu, insert_erase hu]
    · simp [t, hu, erase_insert hu]
  let e : Finset I ≃ Finset I := ⟨t, t, ht, ht⟩
  let b (u : Finset I) := if i ∈ u then a u else 0
  calc
    _ = ∑ u, (b u + b (e u)) := by
      refine sum_congr rfl fun u _ => ?_
      change a (insert i u) = b u + b (t u)
      by_cases hu : i ∈ u
      · simp [t, b, hu, insert_eq_of_mem hu]
      · simp [t, b, hu]
    _ = _ := by rw [sum_add_distrib, e.sum_comp, two_mul]

/-- Scale just the sources containing the distinguished coordinate. -/
def project (i : I) (c : ℝ) (a : Finset I → ℝ) (s : Finset I) : ℝ :=
  if i ∈ s then c * a s else 0

variable {a : Finset I → ℝ} {F G : Finset I → Finset I → ℝ} {i : I}

omit [Fintype I] in
theorem project_nonneg (i : I) (hc : 0 ≤ c) (ha : ∀ s, 0 ≤ a s) :
    ∀ s, 0 ≤ project i c a s := by
  intro s
  unfold project
  split
  · exact mul_nonneg hc (ha s)
  · exact le_rfl

/-- Upper-only sources make the loads equal on the two layers. -/
theorem Balanced.project_symmetry (hg : Balanced (project i c a) G) (u : Finset I) :
    marginal G u = marginal G (insert i u) := by
  refine le_antisymm ?_ (hg.antitone (subset_insert i u))
  by_contra! h
  have h0 (s : Finset I) : G s u ≤ 0 := by
    apply le_of_not_gt
    intro hs
    have hi : i ∈ s := by
      by_contra hn
      have hp := lt_of_lt_of_le hs (hg.toTransport.le_weight s u)
      simp [project, hn] at hp
    have hsub : insert i u ⊆ s := insert_subset hi (hg.down hs)
    exact not_le_of_gt h ((hg.level hs).le.trans (hg.antitone hsub))
  have hu : marginal G u ≤ 0 := sum_nonpos fun s _ => h0 s
  exact not_le_of_gt h (hu.trans (hg.toTransport.marginal_nonneg _))

/-- Duplicating upper columns and halving their weights costs no more in any
row than the input retained by projection. -/
theorem Balanced.copy_cost (hf : Balanced a F) (i : I) (hc : 0 ≤ c) :
    (fun s => c / 2 * ∑ u, F s (insert i u)) ≤ project i c a := by
  intro s
  change c / 2 * (∑ u, F s (insert i u)) ≤ project i c a s
  rw [sum_insert i (F s), show ∀ x : ℝ, c / 2 * (2 * x) = c * x from fun _ => by ring]
  unfold project
  split
  · apply mul_le_mul_of_nonneg_left _ hc
    rw [← hf.row]
    refine sum_le_sum fun u _ => ?_
    split
    · exact le_rfl
    · exact hf.nonneg s u
  · rename_i hn
    have h0 (u : Finset I) : (if i ∈ u then F s u else 0) ≤ 0 := by
      split
      · rename_i hu
        exact le_of_not_gt fun h => hn ((hf.down h : u ⊆ s) hu)
      · exact le_rfl
    exact mul_nonpos_of_nonneg_of_nonpos hc (sum_nonpos fun u _ => h0 u)

/-- The upper input is a subweight of the scaled input and dominates the
scaled copy of the upper columns. Compare the three balanced transports. -/
theorem Balanced.project_bounds (hf : Balanced a F) (hg : Balanced (project i c a) G)
    (hc : 0 ≤ c) (u : Finset I) :
    c / 2 * marginal F (insert i u) ≤ marginal G u ∧
      marginal G u ≤ c * marginal F (insert i u) := by
  have hcopy := hf.copy_columns (fun v => insert i v)
    (fun _ _ h => insert_subset_insert i h) (subset_insert i)
    (fun _ _ h => insert_eq_of_mem ((show _ ⊆ _ from h) (mem_insert_self _ _)))
  have hle : project i c a ≤ fun s => c * a s := by
    intro s
    unfold project
    split
    · exact le_rfl
    · exact mul_nonneg hc (hf.toTransport.weight_nonneg s)
  constructor
  · have h := (hcopy.scale (div_nonneg hc zero_le_two)).marginal_mono hg (hf.copy_cost i hc) u
    rw [marginal_scale] at h
    exact h
  · rw [hg.project_symmetry u]
    have h := hg.marginal_mono (hf.scale hc) hle (insert i u)
    rw [marginal_scale] at h
    exact h

/-- Both transports exist for every input, including zero. On sets
containing `i`, tripling the retained mass gives the stated factors. -/
theorem exists_triple_projection (i : I) (ha : ∀ s, 0 ≤ a s) :
    ∃ F G, Balanced a F ∧ Balanced (project i 3 a) G ∧
      ∀ u, i ∈ u → 3 / 2 * marginal F u ≤ marginal G u ∧ marginal G u ≤ 3 * marginal F u := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  obtain ⟨F, hf⟩ := exists_balanced ha
  obtain ⟨G, hg⟩ := exists_balanced (project_nonneg i h3 ha)
  refine ⟨F, G, hf, hg, ?_⟩
  intro u hu
  simpa only [insert_eq_of_mem hu] using hf.project_bounds hg h3 u

end Direct.Repetition.Flow
