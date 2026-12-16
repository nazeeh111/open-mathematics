import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Equality in the Latin-square imbalance bound

Ordinary distances of columns, indexed from zero. All intermediate sums
are integral. The last conversion divides by three in the rationals.
The lower bound and supporting line are due to Xia, Gomes, Selman and
Szeider (arXiv:2603.08322, Theorem 3). See the accompanying notes for
earlier proofs of the equality criterion and the regularity condition.
-/

namespace Balance
open Finset
variable {n : ℕ}

/-- The entries are symbols and the arguments are the row and column. -/
def IsLatin (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r, Function.Bijective (L r)) ∧ ∀ c, Function.Bijective (fun r => L r c)

/-- A row of the position table is the inverse of a row of the square. -/
structure Layout (n : ℕ) where
  pos : Fin n → Equiv.Perm (Fin n)
  col : ∀ s, Function.Bijective fun i => pos i s

noncomputable def layoutOf {L : Fin n → Fin n → Fin n} (h : IsLatin L) : Layout n where
  pos i := (Equiv.ofBijective (L i) (h.1 i)).symm
  col s := by
    apply Finite.injective_iff_bijective.mp
    intro i j hij
    change (Equiv.ofBijective (L i) (h.1 i)).symm s = (Equiv.ofBijective (L j) (h.1 j)).symm s at hij
    apply (h.2 ((Equiv.ofBijective (L j) (h.1 j)).symm s)).injective
    change L i _ = L j _
    conv_lhs => rw [← hij]
    exact ((Equiv.ofBijective (L i) (h.1 i)).apply_symm_apply s).trans
      ((Equiv.ofBijective (L j) (h.1 j)).apply_symm_apply s).symm

namespace Layout
variable (P : Layout n)

def square (r c : Fin n) := (P.pos r).symm c

theorem latin : IsLatin P.square := by
  refine ⟨fun i => (P.pos i).symm.bijective, fun c => ?_⟩
  apply Finite.injective_iff_bijective.mp
  intro i j h
  change (P.pos i).symm c = (P.pos j).symm c at h
  apply (P.col ((P.pos j).symm c)).injective
  change P.pos i _ = P.pos j _
  conv_lhs => rw [← h]
  simp

@[simp] theorem recover (r s : Fin n) : (layoutOf P.latin).pos r s = P.pos r s := by
  apply (P.pos r).symm.injective
  exact ((Equiv.ofBijective (P.square r) (P.latin.1 r)).apply_symm_apply s).trans
    ((P.pos r).symm_apply_apply s).symm

def D (r t : Fin n) : ℤ := ∑ s, |((P.pos r s).val : ℤ) - (P.pos t s).val|

def centered (r t : Fin n) : ℤ := 3 * P.D r t - n * ((n : ℤ) + 1)

/-- Three times the imbalance over strictly increasing row pairs. -/
def triple : ℤ := ∑ r, ∑ t, if r < t then |P.centered r t| else 0

def imbalance : ℚ := (P.triple : ℚ) / 3

theorem symmetric (r t : Fin n) : P.D r t = P.D t r := by
  unfold D
  exact sum_congr rfl fun _ _ => abs_sub_comm _ _

@[simp] theorem diag (r : Fin n) : P.D r r = 0 := by simp [D]

private theorem line_sum (m : ℕ) :
    2 * ∑ i ∈ range m, ((m : ℤ) - i) = (m : ℤ) * (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have h : (∑ i ∈ range m, ((m : ℤ) + 1 - i)) =
        (∑ i ∈ range m, ((m : ℤ) - i)) + m := by
      simp_rw [show ∀ i : ℕ, (m : ℤ) + 1 - i = (m : ℤ) - i + 1 from fun i => by ring]
      simp [sum_add_distrib]
    rw [h]
    linarith

private theorem grid (m : ℕ) :
    3 * (∑ i ∈ range m, ∑ j ∈ range m, |(i : ℤ) - j|) = (m : ℤ)^3 - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (∑ j ∈ range m, |(m : ℤ) - j|) =
        ∑ j ∈ range m, ((m : ℤ)-j) := by
      refine sum_congr rfl fun j hj => abs_of_nonneg ?_
      have := mem_range.mp hj
      omega
    have h' : (∑ j ∈ range m, |(j : ℤ) - m|) =
        ∑ j ∈ range m, ((m : ℤ)-j) := by
      rw [← h]
      exact sum_congr rfl fun _ _ => abs_sub_comm _ _
    rw [sum_range_succ]
    simp only [sum_range_succ, sum_add_distrib, h, h', sub_self, abs_zero]
    push_cast
    linarith [line_sum m]

theorem row_total (r : Fin n) :
    3 * (∑ t, P.D r t) = (n : ℤ)^3 - n := by
  unfold D
  rw [sum_comm]
  have ht (s : Fin n) := Fintype.sum_bijective _ (P.col s)
    (fun t => |((P.pos r s).val : ℤ) - (P.pos t s).val|)
    (fun j => |((P.pos r s).val : ℤ) - j.val|) (fun _ => rfl)
  simp_rw [ht]
  rw [Equiv.sum_comp (P.pos r) (fun i => ∑ j : Fin n, |(i.val : ℤ) - j.val|)]
  have hi (i : Fin n) := Fin.sum_univ_eq_sum_range (fun j => |(i.val : ℤ) - j|) n
  simp_rw [hi]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)]
  exact grid n

theorem even_distance (r t : Fin n) : ∃ z : ℤ, P.D r t = 2*z := by
  refine ⟨∑ s, max (((P.pos r s).val : ℤ) - (P.pos t s).val) 0, ?_⟩
  have h : (∑ s, (((P.pos r s).val : ℤ) - (P.pos t s).val)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp (P.pos r) (fun i => (i.val : ℤ)),
      Equiv.sum_comp (P.pos t) (fun i => (i.val : ℤ)), sub_self]
  conv_lhs => rw [← add_zero (P.D r t), ← h]
  rw [D, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [abs_eq_max_neg]
  omega

end Layout
end Balance
