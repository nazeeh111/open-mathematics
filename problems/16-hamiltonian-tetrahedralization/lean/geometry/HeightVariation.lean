import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The row-variation argument for lifting heights. A row change is admissible
here if it cannot strictly enlarge the span of the full list of rows.
All statements concern arbitrary vector spaces or scalar inequalities.
-/
namespace HeightVariation

open Submodule
variable {V : Type} [AddCommGroup V] [Module ℝ V] {d : ℕ}

/-- A row detectable by a common zero after substitution must be
independent of the remaining rows when the substitution cannot enlarge
the span. -/
theorem essential (r s : Fin d → V) (z : V →ₗ[ℝ] ℝ)
    (hz : ∀ i, z (r i) = 0)
    (switch : ∀ i, z (s i) ≠ 0)
    (maximal : ∀ i, ¬ span ℝ (Set.range r) <
      span ℝ (Set.range (Function.update r i (s i)))) :
    LinearIndependent ℝ r := by
  classical
  have zeroSpace : span ℝ (Set.range r) ≤ LinearMap.ker z := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hz i)
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  by_contra ha
  let w := Function.update r i (s i)
  let S := span ℝ (Set.range w)
  have other : ∀ j, j ≠ i → r j ∈ S := by
    intro j hj
    have hw : w j = r j := Function.update_of_ne hj _ _
    rw [← hw]
    exact subset_span (Set.mem_range_self j)
  have sum : (∑ j ∈ Finset.univ.erase i, a j • r j) ∈ S := by
    apply Submodule.sum_mem
    intro j hj
    exact S.smul_mem _ (other j (Finset.mem_erase.mp hj).1)
  have eq := Finset.sum_erase_add _ (fun j => a j • r j) (Finset.mem_univ i)
  rw [h] at eq
  change (∑ j ∈ Finset.univ.erase i, a j • r j) + a i • r i = 0 at eq
  have own : a i • r i ∈ S := by
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)]
    exact S.neg_mem sum
  have hri : r i ∈ S := by
    simpa [smul_smul, ha] using S.smul_mem (a i)⁻¹ own
  apply maximal i
  change span ℝ (Set.range r) < S
  constructor
  · apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hij : j = i
    · exact hij.symm ▸ hri
    exact other j hij
  · intro le
    apply switch i
    apply LinearMap.mem_ker.mp
    apply zeroSpace
    apply le
    have hw : w i = s i := Function.update_self _ _ _
    exact subset_span ⟨i, hw⟩

/-- For d rows in dimension at most d, a nonzero annihilator cannot
detect an independently available change in every row. -/
theorem noSimultaneousTie (r s : Fin d → V) (z : V →ₗ[ℝ] ℝ)
    (bound : Module.rank ℝ V ≤ ↑d) (nz : ∃ u, z u ≠ 0)
    (hz : ∀ i, z (r i) = 0)
    (maximal : ∀ i, ¬ span ℝ (Set.range r) <
      span ℝ (Set.range (Function.update r i (s i)))) :
    ∃ i, z (s i) = 0 := by
  by_contra h
  have switch : ∀ i, z (s i) ≠ 0 := fun i eq => h ⟨i, eq⟩
  have li := essential r s z hz switch maximal
  obtain ⟨u, hu⟩ := nz
  have no : u ∉ span ℝ (Set.range r) := by
    have sub : span ℝ (Set.range r) ≤ LinearMap.ker z := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hz i)
    exact fun mem => hu (LinearMap.mem_ker.mp (sub mem))
  have big : LinearIndependent ℝ (Fin.cons u r : Fin (d+1) → V) :=
    linearIndependent_fin_cons.mpr ⟨li, no⟩
  have card := big.cardinal_le_rank.trans bound
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at card
  omega

/-- The ratio version. Zero denominators are excluded only for
the individual detected positive deficits. -/
theorem ratioTest (A B : Fin d → V) (x y : Fin d → ℝ) (z : V →ₗ[ℝ] ℝ)
    (bound : Module.rank ℝ V ≤ ↑d) (hd : 0 < d)
    (pos : ∀ i, 0 < z (B i)) (eq : ∀ i, z (A i) = x i * z (B i))
    (moves : ∀ i, x i ≠ y i) :
    let r := fun i => A i - x i • B i
    ∃ i, span ℝ (Set.range r) <
      span ℝ (Set.range (Function.update r i (A i - y i • B i))) := by
  intro r
  by_contra h
  let s := fun i => A i - y i • B i
  have maximal : ∀ i, ¬ span ℝ (Set.range r) <
      span ℝ (Set.range (Function.update r i (s i))) :=
    fun i m => h ⟨i,m⟩
  have hz : ∀ i, z (r i) = 0 := by
    intro i
    simp [r, eq]
  obtain ⟨i, hi⟩ := noSimultaneousTie r s z bound
    ⟨B ⟨0,hd⟩, (pos _).ne'⟩ hz maximal
  apply moves i
  apply mul_right_cancel₀ (pos i).ne'
  simpa [s,eq,sub_eq_zero] using hi

/-- Inequalities at two supporting planes bracket a positive ratio. -/
theorem bracket {a b x y u v : ℝ} (hb : 0 < b) (hy : 0 < y) (hv : 0 < v)
    (left : a*y ≥ b*x) (right : b*u ≥ a*v) :
    x/y ≤ a/b ∧ a/b ≤ u/v := by
  constructor
  · exact (div_le_div_iff₀ hy hb).mpr (by linarith)
  · exact (div_le_div_iff₀ hb hv).mpr (by linarith)

/-- A maximizing vertex lies above every competitor in the
cross-multiplied score. Only its own slack has to be positive. -/
theorem supportScore {hu hv du dv c : ℝ} (dupos : du > 0)
    (touch : hu = c * du) (bound : hv ≤ c * dv) :
    hv * du ≤ hu * dv := by
  rw [touch]
  have h := mul_le_mul_of_nonneg_right bound dupos.le
  rwa [mul_right_comm c dv du] at h

/-- A nonnegative jump between two tetrahedral sectors. In the
transverse plane the two extreme rays are used as coordinate axes. -/
theorem radialComparison {u v s t : ℝ} (pu : 0 < u) (ps : 0 < s)
    (ordered : v / u ≤ t / s) (distinct : u * t - v * s ≠ 0) :
    0 < u * t - v * s := by
  have h := (div_le_div_iff₀ pu ps).mp ordered
  exact lt_of_le_of_ne (by linarith) distinct.symm

#print axioms supportScore
#print axioms radialComparison
#print axioms essential
#print axioms noSimultaneousTie
#print axioms ratioTest
#print axioms bracket
end HeightVariation
