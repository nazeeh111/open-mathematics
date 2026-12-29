import GridTransfer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block

/-!
# Attainment by disjoint pairs over the five-element field

A block carries a forbidden input, a forbidden output and an extra
hyperplane. The extra test uses the first summand in a direct sum.
-/

noncomputable section
namespace AJT.Blocks
open Matrix
attribute [local instance] AJT.WangYang.primeFive
private abbrev K := ZMod 5

variable {I J : Type} [Fintype I] [Fintype J]

def passes (A : Matrix I I K) (a b x : I → K) : Prop :=
  (∀ i, x i ≠ a i) ∧ ∀ i, A.mulVec x i ≠ b i

def outside (A : Matrix I I K) (a b v : I → K) (c : K) (x : I → K) : Prop :=
  passes A a b x ∧ ∑ i, v i * x i ≠ c

/-- The matrix is indexed by a finite set of exactly n elements. -/
def Attains (n p r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I K)
    (a b v : I → K) (c : K), Fintype.card I = n ∧ IsUnit A.det ∧ v ≠ 0 ∧
      Nat.card {x // passes A a b x} = p ∧ Nat.card {x // outside A a b v c x} = r

/-- The two-coordinate computation does not need a certificate from a solver. -/
theorem pair : Attains 2 8 4 := by
  let B : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]
  let v : Fin 2 → K := ![-2, 1]
  refine ⟨Fin 2, inferInstance, inferInstance, B, 0, 0, v, 0, Fintype.card_fin _, ?_, ?_, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero, det_fin_two_of]
    decide
  · intro h
    have e := congrFun h 1
    exact (by decide : (1 : K) ≠ 0) e
  · change Nat.card {x : Fin 2 → K // (∀ i, x i ≠ 0) ∧ ∀ i, B.mulVec x i ≠ 0} = 8
    rw [Nat.card_eq_fintype_card]
    dsimp only [B]
    decide +kernel
  · change Nat.card {x : Fin 2 → K // ((∀ i, x i ≠ 0) ∧ ∀ i, B.mulVec x i ≠ 0) ∧
      ∑ i, v i * x i ≠ 0} = 4
    rw [Nat.card_eq_fintype_card]
    dsimp only [B,v]
    decide +kernel

theorem singleton : Attains 1 3 2 := by
  let A : Matrix (Fin 1) (Fin 1) K := 1
  refine ⟨Fin 1, inferInstance, inferInstance, A, 0, 1, 1, 2,
    Fintype.card_fin _, by simp [A], one_ne_zero, ?_, ?_⟩
  · change Nat.card {x : Fin 1 → K // (∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ 1} = 3
    rw [Nat.card_eq_fintype_card]
    dsimp only [A]
    decide +kernel
  · change Nat.card {x : Fin 1 → K // ((∀ i, x i ≠ 0) ∧ ∀ i, A.mulVec x i ≠ 1) ∧
      ∑ i, (1 : K) * x i ≠ 2} = 2
    rw [Nat.card_eq_fintype_card]
    dsimp only [A]
    decide +kernel

omit [Fintype I] [Fintype J] in
private theorem product_count (p : (I → K) → Prop) (q : (J → K) → Prop)
    (s : (I ⊕ J → K) → Prop)
    (h : ∀ x, s x ↔ p (x ∘ Sum.inl) ∧ q (x ∘ Sum.inr)) :
    Nat.card {x // s x} = Nat.card {x // p x} * Nat.card {x // q x} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine {
    toFun := fun x => (⟨x.val ∘ Sum.inl, ((h x.val).mp x.property).1⟩,
                       ⟨x.val ∘ Sum.inr, ((h x.val).mp x.property).2⟩)
    invFun := fun y => ⟨Sum.elim y.1.val y.2.val,
      (h _).mpr ⟨y.1.property, y.2.property⟩⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro x
    apply Subtype.ext
    funext i
    cases i <;> rfl
  · intro y
    rfl

private theorem split (A : Matrix I I K) (B : Matrix J J K)
    (a b : I → K) (d e : J → K) (x : I ⊕ J → K) :
    passes (Matrix.fromBlocks A 0 0 B) (Sum.elim a d) (Sum.elim b e) x ↔
      passes A a b (x ∘ Sum.inl) ∧ passes B d e (x ∘ Sum.inr) := by
  simp [passes, Matrix.fromBlocks_mulVec, Sum.forall, and_assoc, and_left_comm, and_comm]

/-- Take a block diagonal sum and remove the hyperplane in its first block. -/
theorem combine {n p r m q s : ℕ} (left : Attains n p r) (right : Attains m q s) :
    Attains (n+m) (p*q) (r*q) := by
  obtain ⟨I, i, ii, A, a, b, v, c, hi, ha, hv, main, extra⟩ := left
  obtain ⟨J, j, jj, B, d, e, _, _, hj, hb, _, count, _⟩ := right
  refine ⟨I ⊕ J, inferInstance, inferInstance, Matrix.fromBlocks A 0 0 B,
    Sum.elim a d, Sum.elim b e, Sum.elim v 0, c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, hi, hj]
  · rw [Matrix.det_fromBlocks_zero₂₁]
    exact ha.mul hb
  · intro h
    apply hv
    funext k
    exact congrFun h (Sum.inl k)
  · rw [← main, ← count]
    exact product_count _ _ _ (split A B a b d e)
  · rw [← extra, ← count]
    apply product_count
    intro x
    simp [outside, split, Fintype.sum_sum_type, and_assoc, and_left_comm, and_comm]

theorem even (k : ℕ) : Attains (2*k+2) (8^(k+1)) (4*8^k) := by
  induction k with
  | zero => simpa using pair
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ 8 (k+1), pow_succ 8 k, ← mul_assoc]
    exact combine ih pair

theorem odd (k : ℕ) : Attains (2*k+3) (8^(k+1)*3) (4*8^k*3) :=
  combine (n := 2*k+2) (m := 1) (even k) singleton

/-- Both minima in each column of Table 1 occur for the same matrix and offsets. -/
theorem table :
    Attains 1 3 2 ∧ Attains 2 8 4 ∧ Attains 3 24 12 ∧ Attains 4 64 32 ∧
    Attains 5 192 96 ∧ Attains 6 512 256 ∧ Attains 7 1536 768 ∧ Attains 8 4096 2048 :=
  ⟨singleton, pair, odd 0, even 1, odd 1, even 2, odd 2, even 3⟩

#print axioms table
#print axioms singleton
#print axioms pair
#print axioms combine
#print axioms even
#print axioms odd
end AJT.Blocks
end
