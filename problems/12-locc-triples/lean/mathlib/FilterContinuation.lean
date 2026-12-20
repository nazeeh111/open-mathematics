import Pairwise
import FilterPath
import QubitBasis

/-!
Use the filter and common qubit basis as the actual second and third
instruments.  Labels may vanish on individual outcomes.
-/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

def intertwines (Q : Gate) (X : Frame) : Prop := Q * Xᴴᵀ = X * skew₂

def respects (Q F : Gate) : Prop := Q * Fᴴᵀ = F * Q

def gram (X : Label → Frame) (F : Gate) (i j : Label) : QubitGate := (X i)ᴴ * F * X j

theorem skew₂_transpose : skew₂ᵀ = -skew₂ := by
  apply Matrix.ext
  intro i j
  rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
    simp [skew₂]

theorem adjoint_intertwines {Q : Gate} {X : Frame}
    (hq : Qᵀ = -Q) (h : intertwines Q X) : Xᴴ * Q = skew₂ * Xᵀ := by
  have eq := congrArg Matrix.transpose h
  rw [transpose_mul,transpose_mul,transpose_transpose,hq,skew₂_transpose,
    Matrix.mul_neg,Matrix.neg_mul] at eq
  exact neg_injective eq

theorem quaternionic_gram {Q F : Gate} {X : Label → Frame}
    (hq : Qᵀ = -Q) (h : ∀ i, intertwines Q (X i)) (hf : respects Q F)
    (i j : Label) : quat (gram X F i j) := by
  unfold quat gram
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    transpose_mul,transpose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← adjoint_intertwines hq (h i),Matrix.mul_assoc _ Q Fᴴᵀ,hf]
  simp only [Matrix.mul_assoc]
  rw [h j]

theorem respects_weight {Q H : Gate} (h : respects Q H) (a t : ℝ) :
    respects Q ((a:ℂ) • path H t) := by
  unfold respects path
  rw [conjTranspose_smul,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
    transpose_smul,transpose_add,transpose_one,transpose_smul,
    Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one, Matrix.mul_smul, h]
  simp [Matrix.smul_mul,Matrix.add_mul]

theorem gram_weight_zero {X : Label → Frame} {H : Gate} {i j : Label}
    (h₀ : trace ((X i)ᴴ * X j) = 0) (h₁ : trace (gram X H i j) = 0)
    (a t : ℝ) : trace (gram X ((a:ℂ) • path H t) i j) = 0 := by
  unfold gram at *
  rw [path,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,trace_smul,trace_add,trace_smul,
    h₀,h₁,smul_zero,add_zero,smul_zero]

theorem gram_cycle (X : Label → Frame) (F : Gate) :
    (trace (gram X F 0 1 * gram X F 1 2 * gram X F 2 0)).re =
      cycle (X 1 * (X 1)ᴴ) (X 2 * (X 2)ᴴ) (X 0 * (X 0)ᴴ) F := by
  unfold cycle gram
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (X 0)ᴴ]
  simp only [Matrix.mul_assoc]

theorem receiver_overlap (K : Gate) (X : Label → Frame) (v : Qubit) (i j : Label) :
    (K * X i * v)ᴴ * (K * X j * v) = vᴴ * gram X (Kᴴ * K) i j * v := by
  simp only [gram,conjTranspose_mul,Matrix.mul_assoc]

theorem filter_continuation {X : Label → Frame} {Q H : Gate}
    (hq : Qᵀ = -Q) (hx : ∀ i, intertwines Q (X i)) (hh : axis H)
    (comm : respects Q H)
    (traces : ∀ i j, i ≠ j → trace ((X i)ᴴ * X j) = 0)
    (filter_traces : ∀ i j, i ≠ j → trace (gram X H i j) = 0)
    (signs :
      let f := cycle (X 1 * (X 1)ᴴ) (X 2 * (X 2)ᴴ) (X 0 * (X 0)ᴴ)
      f 1 < 0 ∧ 0 ≤ f (1-H) ∧ 0 ≤ f (1+H)) :
    continuation X := by
  obtain ⟨B,completeB,prop⟩ := filter_pair _ _ _ H hh signs
  have basis (b : Binary) :
      ∃ v : Binary → Qubit, IsBasis v ∧
        ∀ c i j, i ≠ j → (B b * X i * v c)ᴴ * (B b * X j * v c) = 0 := by
    obtain ⟨⟨a,t,eq⟩,zero⟩ := prop b
    have resp : respects Q ((B b)ᴴ * B b) := by rw [eq]; exact respects_weight comm a t
    have quat_all := quaternionic_gram hq hx resp
    have vanish (i j : Label) (h : i ≠ j) : trace (gram X ((B b)ᴴ * B b) i j) = 0 := by
      rw [eq]
      exact gram_weight_zero (traces i j h) (filter_traces i j h) a t
    obtain ⟨v,ortho,diagonal⟩ := basis_of_cycle (quat_all 0 1) (quat_all 1 2)
      (quat_all 2 0) (vanish 0 1 (by decide)) (vanish 1 2 (by decide))
      (vanish 2 0 (by decide)) ((gram_cycle X _).trans zero)
    refine ⟨v,ortho,?_⟩
    intro c
    apply all_pairs (v := fun i => B b * X i * v c)
    · rw [receiver_overlap]; exact (diagonal c).1
    · rw [receiver_overlap]; exact (diagonal c).2.1
    · rw [receiver_overlap]; exact (diagonal c).2.2
  exact ⟨B,fun b => Classical.choose (basis b),completeB,
    fun b => (Classical.choose_spec (basis b)).1,
    fun b => (Classical.choose_spec (basis b)).2⟩

end
#print axioms filter_continuation
end LOCC.QuquartTree
