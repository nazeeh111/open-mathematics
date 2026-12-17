import Weights
import Mathlib.Algebra.Polynomial.Roots

/-!
# Converting frequency-dependent families to a single frame

A polynomial of degree at most n is determined by n+1 distinct samples.
This permits different sample sets for different frequencies, provided
we reserve n additional slots over each of the original directions.
-/

noncomputable section
namespace AJT.Weights.Path
open Polynomial Finset
variable {A D K : Type} {r n : ℕ}

def node {I : Type} [Fintype I] (i : I) : ℝ := ((Fintype.equivFin I i).val : ℝ)

lemma inj_node (I : Type) [Fintype I] : Function.Injective (node (I := I)) := by
  intro i j h
  apply (Fintype.equivFin I).injective
  exact Fin.ext (Nat.cast_injective (by exact h : (↑(Fintype.equivFin I i).val : ℝ) =
    ↑(Fintype.equivFin I j).val))

section
variable {I : Type} [Fintype I] [DecidableEq I]

def lag (i : I) : ℝ[X] :=
  ∏ j ∈ univ.erase i, (X - Polynomial.C (node j)) * Polynomial.C ((node i-node j)⁻¹)

lemma lag_at (i j : I) : (lag i).eval (node j) = if i = j then 1 else 0 := by
  unfold lag
  rw [eval_prod]
  split
  next e =>
    subst j
    apply prod_eq_one
    intro k hk
    have ne : node i - node k ≠ 0 := sub_ne_zero.mpr (fun eq =>
      (mem_erase.mp hk).1 ((inj_node I eq).symm))
    simp [ne]
  next e =>
    apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm e,mem_univ j⟩)
    simp

lemma degree_lag (i : I) : (lag i).natDegree < Fintype.card I := by
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  apply lt_of_le_of_lt (natDegree_prod_le _ _)
  calc
    _ ≤ ∑ _k ∈ (univ.erase i), 1 := by
      apply sum_le_sum
      intro j _
      exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C,natDegree_C])
    _ < Fintype.card I := by
      simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ]
      omega

def interp (u : I → ℝ) : ℝ[X] := ∑ i, Polynomial.C (u i) * lag i

lemma interp_at (u : I → ℝ) (i : I) : (interp u).eval (node i) = u i := by
  simp [interp,eval_finset_sum,lag_at]

lemma degree_interp (u : I → ℝ) : (interp u).natDegree ≤ Fintype.card I := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact (degree_lag i).le

end

def evalDir (u : A → D → ℝ[X]) (t : ℝ) (a : A) (i : D) := (u a i).eval t

def lifted (u : A → D → ℝ[X]) (t : ℝ) (a : A) (i : D × Fin r) :=
  (u a i.1).eval t * (lag i.2).eval t

def expand (v : A → D → ℝ) (t : ℝ) (a : A) (i : D × Fin r) :=
  v a i.1 * (lag i.2).eval t

variable [Fintype D] [DecidableEq D]

lemma lin_lift (u : A → D → ℝ[X]) (hu : ∀ a i, (u a i).natDegree ≤ n)
    (f : (D × Fin r → ℝ) →ₗ[ℝ] ℝ) (a : A) (hr : 0 < r) :
    ∃ p : ℝ[X], p.natDegree < r+n ∧ ∀ t, f (lifted u t a) = p.eval t := by
  let p := ∑ i : D × Fin r, Polynomial.C (f (Pi.single i 1)) * (u a i.1 * lag i.2)
  refine ⟨p,?_,?_⟩
  · have bp : p.natDegree ≤ r+n-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      apply natDegree_mul_le.trans
      have b := degree_lag i.2
      rw [Fintype.card_fin] at b
      have c := hu a i.1
      omega
    omega
  intro t
  have expan : lifted u t a (r := r) =
      ∑ i : D × Fin r, (lifted u t a i) • (Pi.single i 1 : D × Fin r → ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [expan]
  simp only [p, map_sum, map_smul, smul_eq_mul, eval_finset_sum, eval_mul, eval_C]
  apply Fintype.sum_congr
  intro i
  exact mul_comm _ _

omit [Fintype D] [DecidableEq D] in
lemma compose (l : A → K) (u v : A → D → ℝ) (same : Same l u v)
    (t : ℝ) : Same l (expand (r := r) u t) (expand v t) := by
  intro f b
  let e : (D → ℝ) →ₗ[ℝ] (D × Fin r → ℝ) := {
    toFun := fun x i => x i.1 * (lag i.2).eval t
    map_add' := by intro x y; ext; simp [add_mul]
    map_smul' := by intro c x; ext; simp [mul_assoc] }
  exact same (f.comp e) b

lemma samples (l : A → K) (u : A → D → ℝ[X]) (hu : ∀ a i, (u a i).natDegree ≤ n)
    (hr : 0 < r) (x y : Fin (r+n) → ℝ) (hy : Function.Injective y)
    (f : (D × Fin r → ℝ) →ₗ[ℝ] ℝ) (b : K)
    (h : ∃ j : Fin (r+n) × A, l j.2 = b ∧ f (lifted u (x j.1) j.2) ≠ 0) :
    ∃ j : Fin (r+n) × A, l j.2 = b ∧ f (lifted u (y j.1) j.2) ≠ 0 := by
  obtain ⟨⟨j,a⟩,ha,ne⟩ := h
  obtain ⟨p,bound,ev⟩ := lin_lift u hu f a hr
  by_contra! H
  have zero : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hy
    · intro i
      rw [← ev]
      exact H (i,a) ha
    · rwa [Fintype.card_fin]
  exact ne ((ev (x j)).trans (by simp [zero]))

#print axioms samples

end AJT.Weights.Path
