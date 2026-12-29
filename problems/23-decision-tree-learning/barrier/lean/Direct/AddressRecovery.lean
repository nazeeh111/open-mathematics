import Direct.AddressSearch
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic

/-!
# Exact recovery and an upper bound for the whole search
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

/-- The branch that uses a true control survives both recursive calls.
The first successful pair of children need not have used that branch. -/
theorem complete {b w : ℕ} (h : Addressed f U C b w) :
    ∃ t, learn w b f U = some t := by
  induction b generalizing f U C with
  | zero =>
    rw [learn]
    cases e : table f U w ∅ with
    | some S => exact ⟨_,rfl⟩
    | none =>
      have large : ¬ Fits f U (0+w) := by simpa using table_miss e
      obtain ⟨i,_,hi⟩ := can_split h large
      have pos : 0 < C.card := card_pos.mpr ⟨i,hi⟩
      exact (Nat.not_lt.mpr h.count pos).elim
  | succ b ih =>
    rw [learn]
    cases e : table f U (b+1+w) ∅ with
    | some S => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨i,q,hi⟩ := can_split h (table_miss e)
      have good : i ∈ (options f U).toList := by simpa using q
      exact search_possible good (fun v => ih (h.step hi v))

theorem exact_tree {k w : ℕ} (h : Addressed f U C k w) :
    ∃ t, learn w k f U = some t ∧ (∀ X, t.eval X ↔ f X) ∧
      t.fresh U ∧ t.depth ≤ k+w ∧ t.leaves ≤ 2^(k+w) := by
  obtain ⟨t,e⟩ := complete h
  have v := sound h.inc h.used e
  exact ⟨t,e,v.exact_on,v.fresh,v.small,leaf_bound t v.small⟩

/-- Full ground set. The support hypothesis is stated only on the data,
after the unknown control positions have been fixed. -/
theorem recovery [Fintype I] (k w : ℕ) (f : Finset I → Prop) (inc : Monotone f)
    (promise : ∃ C : Finset I, C.card ≤ k ∧ Flat f C ∧ Width f C w) :
    ∃ t, learn w k f univ = some t ∧ (∀ X, t.eval X ↔ f X) ∧
      t.fresh univ ∧ t.depth ≤ k+w ∧ t.leaves ≤ 2^(k+w) := by
  obtain ⟨S,size,h,small⟩ := promise
  have used : Supports f univ := by intro X; simp
  exact exact_tree (C := S) ⟨inc,used,subset_univ _,size,h,small⟩

/-- Charge a terminal table on every visit and both children of every
proposed test, whether or not execution actually has to continue. -/
def volume (w : ℕ) : ℕ → (Finset I → Prop) → Finset I → ℕ
| 0, _, _ => 2^w
| b+1, g, V =>
  2^(b+1+w) + ∑ i ∈ options g V,
    (volume w b (restrict g i false) (V.erase i) +
     volume w b (restrict g i true) (V.erase i))

theorem work {b w : ℕ} (f : Finset I → Prop) (U : Finset I) :
    volume w b f U + 2^(b+w) ≤ 2 * (4^b * 2^w) := by
  induction b generalizing f U with
  | zero => simp [volume,Nat.two_mul]
  | succ b ih =>
    let N : ℕ := 2 * (4^b * 2^w) - 2^(b+w)
    have limb : ∀ g : Finset I → Prop, ∀ V, volume w b g V ≤ N := by
      intro g V
      exact (Nat.le_sub_iff_add_le (le_trans (Nat.le_add_left _ _) (ih g V))).mpr (ih g V)
    have cap := ih f U
    have slots := options_size f U
    have bound : (∑ i ∈ options f U,
        (volume w b (restrict f i false) (U.erase i) +
         volume w b (restrict f i true) (U.erase i))) ≤ 2 * (N+N) := by
      refine le_trans (sum_le_sum (s := options f U) (g := fun _ => N+N)
        (fun _ _ => Nat.add_le_add (limb _ _) (limb _ _))) ?_
      simpa using Nat.mul_le_mul_right (N+N) slots
    rw [volume,Nat.succ_add,pow_succ,pow_succ]
    rw [show 4^b * 4 * 2^w = 4 * (4^b * 2^w) by ac_rfl]
    unfold N at bound
    omega

end Direct.Address
