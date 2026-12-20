import PhysicalTree
import Mathlib.Data.Matrix.Notation

/-!
Compile algebraic one-way or binary qubit branches into four-dimensional
Kraus instruments. The unoccupied local space and padded histories are included.
-/

open Matrix
open scoped BigOperators
namespace LOCC.QuquartTree
noncomputable section

def rightComplete {ι : Type*} [Fintype ι] (X : ι → Gate) : Prop :=
  ∑ a, X a * (X a)ᴴ = 1

theorem transpose_complete {ι : Type*} [Fintype ι] {X : ι → Gate} (h : rightComplete X) :
    instrument (fun a => (X a)ᵀ) := by
  have comm (M : Gate) : (Mᴴ)ᵀ = (Mᵀ)ᴴ := rfl
  have h' := congrArg Matrix.transpose h
  simpa only [transpose_sum,transpose_mul,comm,transpose_one] using h'

def separated (D : Label → Gate) : Prop :=
  ∃ v : Label → Column, ∃ r : Row, (∀ i, D i = v i * r) ∧
    ∀ i j, i ≠ j → (v i)ᴴ * v j = 0

theorem separated_zero : separated (fun _ => 0) := by
  refine ⟨fun _ => 0,0,?_,?_⟩ <;> simp

theorem separated_readout {D : Label → Gate} (h : separated D) :
    ∃ R : Label → Gate, instrument R ∧ ∀ i j, j ≠ i → R j * D i = 0 := by
  obtain ⟨v,r,fac,orth⟩ := h
  refine ⟨readout v, readout_complete orth, ?_⟩
  intro i j bad
  rw [fac i, ← Matrix.mul_assoc, readout_correct orth i j bad,Matrix.zero_mul]

def compile (A : First → Gate) (B : First → Binary → Gate)
    (C : First → Binary → Binary → Gate)
    (R : First → Binary → Binary → Label → Gate) : Protocol
  | .a₀ a => (A a)ᵀ
  | .b₁ a b => B a b
  | .a₂ a b c => (C a b c)ᵀ
  | .b₃ a b c j => R a b c j

theorem tree_of_separated {U : Input}
    (A : First → Gate) (B : First → Binary → Gate)
    (C : First → Binary → Binary → Gate)
    (first : rightComplete A) (filter : ∀ a, instrument (B a))
    (last : ∀ a b, rightComplete (C a b))
    (leaves : ∀ a b c, separated (fun i => B a b * U i * A a * C a b c)) :
    exactTree U := by
  have r (a : First) (b c : Binary) := separated_readout (leaves a b c)
  let R := fun a b c => Classical.choose (r a b c)
  refine ⟨compile A B C R, ⟨transpose_complete first, filter,
      fun a b => transpose_complete (last a b),
      fun a b c => (Classical.choose_spec (r a b c)).1⟩, ?_⟩
  intro i a b c j bad
  have zero : R a b c j * (B a b * U i * A a * C a b c) = 0 :=
    (Classical.choose_spec (r a b c)).2 i j bad
  simp only [Matrix.mul_assoc] at zero
  simp only [branch,compile,transpose_mul,transpose_transpose,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc,zero,smul_zero]

abbrev Frame := Matrix First Binary ℂ
abbrev Qubit := Matrix Binary Unit ℂ
abbrev QubitGate := Matrix Binary Binary ℂ

def IsBasis (v : Binary → Qubit) : Prop := ∑ c, v c * (v c)ᴴ = 1

/-- A conditional binary filter and qubit basis, with explicitly orthogonal
    receiver columns for each outcome. -/
def continuation (X : Label → Frame) : Prop :=
  ∃ B : Binary → Gate, ∃ v : Binary → Binary → Qubit,
    instrument B ∧ (∀ b, IsBasis (v b)) ∧
    ∀ b c i j, i ≠ j →
      (B b * X i * v b c)ᴴ * (B b * X j * v b c) = 0

/-- A complete binary split padded to four local slots by unused outcomes. -/
def pad {α : Type*} [Zero α] (f : Binary → α) : First → α :=
  ![f 0, f 1, 0, 0]

theorem pad_cases {α : Type*} [Zero α] (f : Binary → α) (a : First) :
    pad f a = f 0 ∨ pad f a = f 1 ∨ pad f a = 0 := by
  have tri : ∀ j : First, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases tri a with rfl | rfl | rfl | rfl <;> simp [pad]

theorem pad_frames {M : Binary → Frame} (completeM : ∑ a, M a * (M a)ᴴ = 1)
    {E : Frame} (isometry : Eᴴ * E = 1) :
    rightComplete (fun a => pad M a * Eᴴ) := by
  have e (X : Frame) : X * Eᴴ * (X * Eᴴ)ᴴ = X * Xᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc X Eᴴ E,isometry,Matrix.mul_one]
  unfold rightComplete
  simp only [e, Fin.sum_univ_four]
  simpa [pad,Fin.sum_univ_two] using completeM

/-- Extend a qubit measurement to the full four-space by assigning the
    orthogonal complement to the first outcome. -/
def extendQubit (E : Frame) (e : Column) (v : Binary → Qubit) (c : Binary) : Gate :=
  E * v c * eᴴ + if c = 0 then 1-E*Eᴴ else 0

theorem extend_action {E : Frame} (isometry : Eᴴ * E = 1)
    (e : Column) (v : Binary → Qubit) (c : Binary) :
    Eᴴ * extendQubit E e v c = v c * eᴴ := by
  have h : Eᴴ * (1-E*Eᴴ) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,isometry,Matrix.one_mul,sub_self]
  rw [extendQubit,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,isometry,
    Matrix.one_mul]
  split <;> simp [h]

theorem extend_complete {E : Frame} {e : Column}
    (isometry : Eᴴ * E = 1) (he : eᴴ * e = 1) (image : E * Eᴴ * e = e)
    {v : Binary → Qubit} (basis : IsBasis v) :
    rightComplete (extendQubit E e v) := by
  let P := 1-E*Eᴴ
  have hP : Pᴴ = P := by simp [P,conjTranspose_mul]
  have square : P * P = P := by
    have h : P * E = 0 := by
      rw [show P = 1-E*Eᴴ from rfl,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
        isometry,Matrix.mul_one,sub_self]
    calc
      _ = P * (1-E*Eᴴ) := rfl
      _ = P := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,
        Matrix.zero_mul,sub_zero]
  have pe : P * e = 0 := by
    rw [show P = 1-E*Eᴴ from rfl, Matrix.sub_mul, Matrix.one_mul, image, sub_self]
  have ep : eᴴ * P = 0 := by
    simpa only [conjTranspose_mul,hP,conjTranspose_zero] using congrArg Matrix.conjTranspose pe
  let X (c : Binary) := E * v c * eᴴ
  have prod (c : Binary) : X c * (X c)ᴴ = E * (v c * (v c)ᴴ) * Eᴴ := by
    simp only [X,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ eᴴ e,he,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have xP : X 0 * P = 0 := by
    rw [show X 0 = E * v 0 * eᴴ from rfl,Matrix.mul_assoc,ep,Matrix.mul_zero]
  have Px : P * (X 0)ᴴ = 0 := by
    simpa only [conjTranspose_mul,hP,conjTranspose_zero] using congrArg Matrix.conjTranspose xP
  have first : extendQubit E e v 0 = X 0 + P := by simp [extendQubit,X,P]
  have second : extendQubit E e v 1 = X 1 := by simp [extendQubit,X]
  have sumv : v 0 * (v 0)ᴴ + v 1 * (v 1)ᴴ = 1 := by
    simpa [IsBasis,Fin.sum_univ_two] using basis
  unfold rightComplete
  rw [Fin.sum_univ_two,first,second,conjTranspose_add,hP,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_add,xP,Px,square,add_zero,zero_add,prod,prod]
  rw [add_right_comm,← Matrix.add_mul,← Matrix.mul_add,sumv,Matrix.mul_one]
  unfold P
  rw [add_comm, sub_add_cancel]

theorem padded_continuation {U : Input} {M : Binary → Frame}
    (cont : ∀ a, continuation (fun i => U i * M a)) :
    ∀ a, continuation (fun i => U i * pad M a) := by
  intro a
  rcases pad_cases M a with eq | eq | eq
  · rw [eq]; exact cont 0
  · rw [eq]; exact cont 1
  · obtain ⟨B,v,hB,hv,_⟩ := cont 0
    refine ⟨B,v,hB,hv,?_⟩
    simp [eq]

theorem binary_tree {U : Input} {M : Binary → Frame}
    (completeM : ∑ a, M a * (M a)ᴴ = 1)
    (cont : ∀ a, continuation (fun i => U i * M a))
    {E : Frame} {e : Column} (isometry : Eᴴ * E = 1) (he : eᴴ * e = 1)
    (image : E * Eᴴ * e = e) : exactTree U := by
  have p := padded_continuation cont
  let B := fun a => Classical.choose (p a)
  let v := fun a => Classical.choose (Classical.choose_spec (p a))
  have data (a : First) : instrument (B a) ∧ (∀ b, IsBasis (v a b)) ∧
      ∀ b c i j, i ≠ j →
        (B a b * (U i * pad M a) * v a b c)ᴴ *
          (B a b * (U j * pad M a) * v a b c) = 0 :=
    Classical.choose_spec (Classical.choose_spec (p a))
  apply tree_of_separated (fun a => pad M a * Eᴴ) B
    (fun a b => extendQubit E e (v a b)) (pad_frames completeM isometry)
    (fun a => (data a).1)
    (fun a b => extend_complete isometry he image ((data a).2.1 b))
  intro a b c
  refine ⟨fun i => B a b * (U i * pad M a) * v a b c, eᴴ, ?_, (data a).2.2 b c⟩
  intro i
  simp only [Matrix.mul_assoc,extend_action isometry]

/-- A one-message basis protocol is also an exact fixed-depth tree. -/
theorem one_way_tree {U : Input} (v : First → Column)
    (basis : ∑ a, v a * (v a)ᴴ = 1)
    (ht : ∀ a, (v a)ᴴ * v a = 1)
    (hollow : ∀ a i j, i ≠ j → (U i * v a)ᴴ * (U j * v a) = 0) :
    exactTree U := by
  let A (a : First) := v a * (v a)ᴴ
  let dummy : Binary → Gate := ![1, 0]
  have hA : rightComplete A := by
    have hp (a : First) : A a * (A a)ᴴ = v a * (v a)ᴴ := by
      unfold A
      rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc _ (v a)ᴴ (v a),ht,Matrix.mul_one]
    simpa only [rightComplete,hp] using basis
  have hB : instrument dummy := by simp [dummy,instrument,Fin.sum_univ_two]
  have hC : rightComplete dummy := by simp [dummy,rightComplete,Fin.sum_univ_two]
  apply tree_of_separated A (fun _ => dummy) (fun _ _ => dummy) hA (fun _ => hB)
    (fun _ _ => hC)
  intro a b c
  have two : ∀ j : Binary, j = 0 ∨ j = 1 := by decide
  rcases two b with rfl | rfl <;> rcases two c with rfl | rfl
  · refine ⟨fun i => U i * v a,(v a)ᴴ,?_,hollow a⟩
    intro i
    simp [dummy,A,Matrix.mul_assoc]
  all_goals simpa [dummy] using separated_zero

end

#print axioms tree_of_separated
#print axioms binary_tree
#print axioms one_way_tree

end LOCC.QuquartTree
