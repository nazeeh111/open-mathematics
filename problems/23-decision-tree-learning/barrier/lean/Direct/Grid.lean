import Direct.Directions
import Mathlib.LinearAlgebra.Lagrange

/-!
Evaluate the tensor Lagrange interpolant on the entire affine space.
Use ordinary univariate polynomials for each line. In particular one
direction can be used for every message, including zero polynomials.
-/

open Finset Polynomial
open scoped BigOperators Classical
noncomputable section

namespace Direct.Coding.Grid

set_option maxHeartbeats 1000000

variable {F : Type} [Field F] {r b d : ℕ} (node : Fin r ↪ F)
    (e : F ≃+ Word b)

abbrev Cells (r d : ℕ) := Fin d → Fin r

def base (g : Cells r d) (j : Fin d) := node (g j)

def line (g : Cells r d) (w : Fin d → F) (t : F) (j : Fin d) :=
  node (g j) + w j*t

theorem line_injective (g : Cells r d) (t : F) (ht : t ≠ 0) :
    Function.Injective (fun w => line node g w t) := by
  intro v w he
  funext j
  exact mul_right_cancel₀ ht (add_left_cancel (congrFun he j))

def value (x : Cells r d → Word b) (p : Fin d → F) : F :=
  ∑ g : Cells r d, e.symm (x g) *
    ∏ j : Fin d, (Lagrange.basis univ node (g j)).eval (p j)

theorem at_node (x : Cells r d → Word b) (g : Cells r d) :
    value node e x (base node g) = e.symm (x g) := by
  unfold value
  rw [sum_eq_single g]
  · have diagonal : ∀ j : Fin d,
        (Lagrange.basis univ node (g j)).eval (base node g j) = 1 :=
      fun _ => Lagrange.eval_basis_self node.injective.injOn (mem_univ _)
    simp [diagonal]
  · intro i _ ne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    have off : (Lagrange.basis univ node (i j)).eval (base node g j) = 0 :=
      Lagrange.eval_basis_of_ne hj (mem_univ _)
    rw [prod_eq_zero (mem_univ j) off,mul_zero]
  simp

def encode (x : Cells r d → Word b) (p : Fin d → F) : Word b :=
  e (value node e x p)

theorem additive (x y : Cells r d → Word b) :
    encode node e (x+y) = encode node e x + encode node e y := by
  funext p
  simp only [encode,value,Pi.add_apply,map_add,add_mul,sum_add_distrib]

def along (x : Cells r d → Word b) (g : Cells r d) (w : Fin d → F) : F[X] :=
  ∑ i : Cells r d, C (e.symm (x i)) *
    ∏ j : Fin d, (Lagrange.basis univ node (i j)).comp (C (node (g j)) + C (w j)*X)

theorem on_line (x : Cells r d → Word b) (g : Cells r d) (w : Fin d → F) (t : F) :
    (along node e x g w).eval t = value node e x (line node g w t) := by
  simp only [along,value,line,eval_finset_sum,eval_mul,eval_C,eval_prod,eval_comp,eval_add,eval_X]

theorem small_degree (x : Cells r d → Word b) (g : Cells r d) (w : Fin d → F) :
    (along node e x g w).natDegree ≤ d*r := by
  unfold along
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  apply LE.le.trans _ (show (∑ _j : Fin d, r) ≤ d*r by simp)
  apply Finset.sum_le_sum
  intro j _
  have linear : (C (node (g j)) + C (w j)*X).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    exact natDegree_mul_le.trans (by simp)
  apply natDegree_comp_le.trans
  rw [Lagrange.natDegree_basis node.injective.injOn (mem_univ _),card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul (Nat.sub_le r 1) linear).trans_eq (mul_one _)

theorem line_zero (g : Cells r d) (w : Fin d → F) (T : Finset F)
    (many : d*r < T.card) (x : Cells r d → Word b)
    (zeros : ∀ t ∈ T, encode node e x (line node g w t) = 0) : x g = 0 := by
  have hdeg : (along node e x g w).degree < T.card := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact WithBot.coe_lt_coe.mpr ((small_degree node e x g w).trans_lt many)
  have hpoly : along node e x g w = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero T hdeg
    intro t ht
    rw [on_line]
    apply e.injective
    rw [map_zero]
    exact zeros _ ht
  have atZero : line node g w 0 = base node g := by funext j; simp [line,base]
  have h := on_line node e x g w 0
  rw [hpoly,eval_zero,atZero,at_node] at h
  exact e.symm.injective (by rw [map_zero]; exact h.symm)

/-- The only numerical premise is the length of a line relative to
the total degree. The field order is also the locality bound. -/
def outer [Fintype F] (room : 2*(d*r+1) ≤ Fintype.card F) :
    Outer (Cells r d) (Fin d → F) b (Fintype.card F) :=
  from_lines (encode node e) (additive node e) (line node) (line_injective node)
    room (line_zero node e)

end Direct.Coding.Grid
