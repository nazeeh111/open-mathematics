import Mathlib.Tactic.Abel
import QuquartTree
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A complete fixed-depth Kraus tree is a probability-preserving instrument.
We also construct its final measurement from orthogonal surviving columns,
explicitly allocating the unused complement to label zero.
-/

open Matrix
open scoped BigOperators
namespace LOCC.QuquartTree

noncomputable section

/-- Squared Frobenius norm of the unnormalised coefficient matrix. -/
def weight (X : Gate) : ℂ := trace (Xᴴ * X)

theorem weight_formula (X : Gate) : weight X =
    ((∑ i, ∑ j, Complex.normSq (X j i) : ℝ) : ℂ) := by
  simp only [weight, trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]

theorem weight_transpose (X : Gate) : weight Xᵀ = weight X := by
  rw [weight_formula,weight_formula]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem weight_zero : weight 0 = 0 := by simp [weight]

theorem left_conservation {N : Type*} [Fintype N] {K : N → Gate}
    (completeK : instrument K) (X : Gate) :
    ∑ i, weight (K i * X) = weight X := by
  calc
    _ = trace (Xᴴ * (∑ i, (K i)ᴴ * K i) * X) := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,trace_sum,weight,conjTranspose_mul,
        Matrix.mul_assoc]
    _ = weight X := by rw [completeK,Matrix.mul_one]; rfl

theorem right_conservation {N : Type*} [Fintype N] {K : N → Gate}
    (completeK : instrument K) (X : Gate) :
    ∑ i, weight (X * (K i)ᵀ) = weight X := by
  have h := left_conservation completeK Xᵀ
  have ht (i : N) : weight (X * (K i)ᵀ) = weight (K i * Xᵀ) := by
    rw [← weight_transpose,Matrix.transpose_mul,Matrix.transpose_transpose]
  simpa only [ht] using h.trans (weight_transpose X)

theorem normalized_weight {U : Input} (hU : orthogonalUnitaries U) (i : Label) :
    weight ((1/2 : ℂ) • U i) = 1 := by
  rw [weight,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hU.1 i]
  simp only [trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  norm_num

/-- The message tree preserves the total probability for each label.
    No assumption about success is used. -/
theorem complete_probability {U : Input} {K : Protocol}
    (hU : orthogonalUnitaries U) (hK : complete K) (i : Label) :
    ∑ a, ∑ b, ∑ c, ∑ j, weight (branch U K i a b c j) = 1 := by
  let X := (1/2 : ℂ) • U i
  let M (a : First) := X * (K (.a₀ a))ᵀ
  let N (a : First) (b : Binary) := K (.b₁ a b) * M a
  have terminal (a : First) (b c : Binary) :
      ∑ j, weight (branch U K i a b c j) =
        weight (N a b * (K (.a₂ a b c))ᵀ) := by
    simpa only [branch,N,M,X,Matrix.transpose_mul,Matrix.mul_assoc] using
      left_conservation (hK.2.2.2 a b c) (N a b * (K (.a₂ a b c))ᵀ)
  have second (a : First) (b : Binary) :
      ∑ c, weight (N a b * (K (.a₂ a b c))ᵀ) = weight (N a b) :=
    right_conservation (hK.2.2.1 a b) (N a b)
  have first (a : First) : ∑ b, weight (N a b) = weight (M a) :=
    left_conservation (hK.2.1 a) (M a)
  have initial : ∑ a, weight (M a) = weight X := right_conservation hK.1 X
  simp only [terminal,second,first,initial]
  exact normalized_weight hU i

def probability (U : Input) (K : Protocol) (i j : Label) : ℂ :=
  ∑ a, ∑ b, ∑ c, weight (branch U K i a b c j)

/-- Completeness and the vanishing of each wrong branch imply the exact
    identity transition matrix in the original state coordinates. -/
theorem probability_identity {U : Input} {K : Protocol}
    (hU : orthogonalUnitaries U) (hK : complete K)
    (success : eliminatesWrongLabels U K) (i j : Label) :
    probability U K i j = if j = i then 1 else 0 := by
  by_cases yes : j = i
  · subst j
    rw [if_pos rfl,probability]
    have terminal (a : First) (b c : Binary) :
        ∑ j, weight (branch U K i a b c j) = weight (branch U K i a b c i) := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro l _ hl
      rw [success i a b c l hl,weight_zero]
    simpa only [terminal] using complete_probability hU hK i
  · have wrong (a : First) (b c : Binary) : branch U K i a b c j = 0 :=
      success i a b c j yes
    simp [probability,wrong,weight_zero,yes]

abbrev Column := Matrix (Fin 4) Unit ℂ
abbrev Row := Matrix Unit (Fin 4) ℂ

def lengthSq (v : Column) : ℂ := (vᴴ * v) () ()

theorem lengthSq_star (v : Column) : star (lengthSq v) = lengthSq v := by
  have h : (vᴴ * v)ᴴ = vᴴ * v := by simp [conjTranspose_mul]
  exact congrArg (fun X : Matrix Unit Unit ℂ => X () ()) h

theorem lengthSq_zero {v : Column} (h : lengthSq v = 0) : v = 0 := by
  have eq := congrArg Complex.re h
  simp only [lengthSq,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.re_sum,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.zero_re] at eq
  ext i j
  cases j
  have hle := Finset.single_le_sum (f := fun i => Complex.normSq (v i ()))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [eq] at hle
  exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))

/-- Zero columns give the zero projector. -/
def support (v : Column) : Gate := (lengthSq v)⁻¹ • (v * vᴴ)

theorem support_star (v : Column) : (support v)ᴴ = support v := by
  rw [support,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    star_inv₀,lengthSq_star]

theorem support_fixes (v : Column) : support v * v = v := by
  by_cases zero : lengthSq v = 0
  · rw [lengthSq_zero zero,Matrix.mul_zero]
  have h : v * (vᴴ * v) = lengthSq v • v := by
    ext i j
    cases j
    simp [Matrix.mul_apply,lengthSq,smul_eq_mul,mul_comm]
  rw [support,Matrix.smul_mul,Matrix.mul_assoc,h,smul_smul,inv_mul_cancel₀ zero,one_smul]

theorem support_sq (v : Column) : support v * support v = support v := by
  calc
    _ = (lengthSq v)⁻¹ • ((support v * v) * vᴴ) := by
      rw [Matrix.mul_assoc,← Matrix.mul_smul]; rfl
    _ = support v := by rw [support_fixes]; rfl

theorem support_kills {v w : Column} (h : vᴴ * w = 0) : support v * w = 0 := by
  rw [support,Matrix.smul_mul,Matrix.mul_assoc,h,Matrix.mul_zero,smul_zero]

theorem support_cross {v w : Column} (h : vᴴ * w = 0) :
    support v * support w = 0 := by
  calc
    _ = (lengthSq w)⁻¹ • ((support v * w) * wᴴ) := by
      rw [Matrix.mul_assoc,← Matrix.mul_smul]; rfl
    _ = 0 := by rw [support_kills h,Matrix.zero_mul,smul_zero]

def readout (v : Label → Column) (j : Label) : Gate :=
  if j = 0 then 1 - support (v 1) - support (v 2) else support (v j)

theorem readout_complete {v : Label → Column}
    (orth : ∀ i j, i ≠ j → (v i)ᴴ * v j = 0) : instrument (readout v) := by
  have ij := support_cross (orth 1 2 (by decide))
  have ji := support_cross (orth 2 1 (by decide))
  let D := 1 - support (v 1) - support (v 2)
  have dstar : Dᴴ = D := by simp [D,support_star]
  have d₁ : D * support (v 1) = 0 := by
    simp [D,Matrix.sub_mul,support_sq,ji]
  have d₂ : D * support (v 2) = 0 := by
    simp [D,Matrix.sub_mul,support_sq,ij]
  have d_sq : D * D = D := by
    change D * (1 - support (v 1) - support (v 2)) = D
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,d₁,d₂,sub_zero,sub_zero]
  unfold instrument
  rw [Fin.sum_univ_three]
  have e₀ : readout v 0 = D := if_pos rfl
  have e₁ : readout v 1 = support (v 1) := if_neg (by decide)
  have e₂ : readout v 2 = support (v 2) := if_neg (by decide)
  rw [e₀,e₁,e₂,dstar,d_sq,support_star,support_star,support_sq,support_sq]
  simp only [D,sub_eq_add_neg]
  abel

theorem readout_correct {v : Label → Column}
    (orth : ∀ i j, i ≠ j → (v i)ᴴ * v j = 0)
    (i j : Label) (wrong : j ≠ i) : readout v j * v i = 0 := by
  by_cases z : j = 0
  · subst j
    rw [readout,if_pos rfl,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul]
    have all : ∀ j : Label, (0 : Label) ≠ j → j = 1 ∨ j = 2 := by decide
    have cases := all i wrong
    rcases cases with rfl | rfl
    · rw [support_fixes,support_kills (orth 2 1 (by decide)),sub_self,sub_zero]
    · rw [support_fixes,support_kills (orth 1 2 (by decide)),sub_zero,sub_self]
  · rw [readout,if_neg z,support_kills (orth j i wrong)]

end

#print axioms probability_identity
#print axioms readout_complete
#print axioms readout_correct

end LOCC.QuquartTree
