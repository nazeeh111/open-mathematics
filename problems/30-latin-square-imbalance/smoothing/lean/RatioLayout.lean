import RankChange
import Mathlib.Algebra.Group.Units.Equiv

/-! The group may be noncyclic. Each nonidentity ratio occurs once in
every row of the ordered distance matrix of a multiplication table. -/

namespace Balance.Smoothing
open Finset
noncomputable section

variable {G : Type} [Group G] {n : ℕ} (e : Fin n ≃ G) (Q : G ≃ Fin n)

def productTable : Layout n where
  pos i := (e.trans (Equiv.mulLeft (e i))).trans Q
  col s := Q.bijective.comp ((Equiv.mulRight (e s)).bijective.comp e.bijective)

lemma product_entry (i x : Fin n) :
    (productTable e Q).pos i x = Q (e i * e x) := rfl

theorem product_latin : IsLatin (productTable e Q).square :=
  (productTable e Q).latin

variable [Fintype G]

def cost (c : G) : ℤ :=
  ∑ x, |((Q x).val : ℤ) - (Q (c*x)).val|

theorem product_distance (i j : Fin n) :
    (productTable e Q).D i j = cost Q (e j / e i) := by
  unfold cost Layout.D
  let E : Fin n ≃ G := e.trans (Equiv.mulLeft (e i))
  rw [← E.sum_comp (fun x => |((Q x).val : ℤ) - (Q (e j / e i * x)).val|)]
  apply sum_congr rfl
  intro x _
  change |((Q (e i * e x)).val : ℤ) - (Q (e j * e x)).val| =
    |((Q (e i * e x)).val : ℤ) - (Q (e j / e i * (e i * e x))).val|
  rw [← mul_assoc, div_mul_cancel]

theorem edited_distance (R : Runs n) (i j : Fin n) :
    (layoutOf (R.latin (productTable e Q))).D i j =
      cost (Q.trans R.edit) (e j / e i) := by
  rw [← product_distance e, R.changed_distance]
  rfl

theorem inverse_cost (c : G) : cost Q c⁻¹ = cost Q c := by
  unfold cost
  rw [← Equiv.sum_comp (Equiv.mulLeft c)
    (fun x => |((Q x).val : ℤ) - (Q (c⁻¹ * x)).val|)]
  apply sum_congr rfl
  intro x _
  change |((Q (c*x)).val : ℤ) - (Q (c⁻¹ * (c*x))).val| = _
  rw [inv_mul_cancel_left, abs_sub_comm]

variable [DecidableEq G]

def absCost (c : G) : ℤ :=
  if c = 1 then 0 else |3 * cost Q c - (n : ℤ) * (n+1)|

theorem row_error (i : Fin n) :
    (∑ j, if j = i then (0 : ℤ) else |(productTable e Q).centered i j|) =
    ∑ c, absCost Q c := by
  let E := e.trans (Equiv.divRight (e i))
  rw [← E.sum_comp (absCost Q)]
  apply sum_congr rfl
  intro j _
  have hh : E j = 1 ↔ j = i := by
    change e j / e i = 1 ↔ j = i
    rw [div_eq_one, e.injective.eq_iff]
  simp only [absCost, hh, Layout.centered, product_distance]
  rfl

theorem total_error :
    2 * (productTable e Q).triple = (n : ℤ) * ∑ c, absCost Q c := by
  rw [← Layout.off_abs]
  simp only [row_error, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [DecidableEq G] in
theorem window_of_cost (h : ∀ c : G, c ≠ 1 →
    cost Q c = low n ∨ cost Q c = low n + 2) :
    (productTable e Q).window := by
  intro i j hij
  rw [product_distance]
  exact h _ (fun hc => hij (e.injective (div_eq_one.mp hc)).symm)

end
end Balance.Smoothing
