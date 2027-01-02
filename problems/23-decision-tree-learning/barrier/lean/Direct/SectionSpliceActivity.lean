import Direct.SectionSpliceSwitch
import Direct.SectionPriceSplice
import Direct.FitDisc

/-!
# From switch activity to an observable edge density

Only the positions other than the anchor need to be overwritten to make
an active section exhibit the chosen changing edge. The full-cube estimate
of the edge density uses two target evaluations per sample word.
-/

open Finset UniformBarrier
open Direct.Repetition.Cut Direct.Repetition.Prune
namespace Direct.Section.Splice

variable {I J : Type} [DecidableEq I] [Fintype I] {B : Finset I}
    {i : I} {f : Event I} {b : ℕ}

instance decActive (f : Event I) (B : Finset I) (x : Input I) :
    Decidable (Active f B x) := by
  unfold Active
  infer_instance

def contexts (f : Event I) (B : Finset I) : Finset (Input I) := univ.filter (Active f B)

theorem mem_contexts {x : Input I} : x ∈ contexts f B ↔ Active f B x := by
  simp only [contexts, mem_filter, mem_univ, true_and]

def activity (f : Event I) (B : Finset I) : ℚ :=
  ((contexts f B).card : ℚ) / Fintype.card (Input I)

def edgeDensity (f : Event I) (i : I) : ℚ :=
  ((Price.solutions (edge f i)).card : ℚ) / (2 : ℚ)^Fintype.card I

theorem Switch.activity_count (sw : Switch f B) (hi : i ∈ B) (used : Essential f i) :
    (contexts f B).card ≤ (Price.solutions (edge f i)).card * 2^(B.card - 1) := by
  obtain ⟨w, hw⟩ := used
  rw [← card_erase_of_mem hi]
  refine refill_bound _ _ _ w ?_
  intro x hx
  have eq : overwrite (B.erase i) x (fun j => w j) = splice (B.erase i) w x := by
    funext j
    by_cases hj : j ∈ B.erase i <;> simp [overwrite, splice, hj]
  rw [eq, Price.mem_solutions, (sw.split hi hw).paste hw]
  exact mem_contexts.mp hx

theorem Switch.activity_le (sw : Switch f B) (hi : i ∈ B) (used : Essential f i)
    (size : B.card ≤ b) : activity f B ≤ edgeDensity f i * 2^(b-1) := by
  have le := (sw.activity_count hi used).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right size 1)))
  rw [activity, edgeDensity, div_mul_eq_mul_div]
  have eq : (Fintype.card (Input I) : ℚ) = (2 : ℚ)^Fintype.card I := by
    simp [Input, Fintype.card_fun]
  rw [eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

theorem influence_blank (f : Event I) (i : I) :
    influence f blank i = edgeDensity f i := by
  rw [influence, rest_blank, dist_card, edgeDensity]
  have same : (univ.filter fun x => fixBit f i false x ≠ fixBit f i true x) =
      Price.solutions (edge f i) := by
    ext x
    rw [Price.mem_solutions, edge_iff, mem_filter, and_iff_right (mem_univ _)]
    rfl
  rw [same]
  simp [Input, Fintype.card_fun]

theorem estimate_le [Fintype J] {W : J → Input I} {δ : ℚ}
    (reg : Direct.Fit.Regular W δ) (t : DT I) {s : ℕ} (cap : t.leaves ≤ s) (i : I) :
    |Direct.Fit.edge W t.run blank i - edgeDensity t.run i| ≤ (s : ℚ)^2 * δ := by
  rw [← influence_blank]
  exact reg.edge_le t cap blank i

end Direct.Section.Splice
