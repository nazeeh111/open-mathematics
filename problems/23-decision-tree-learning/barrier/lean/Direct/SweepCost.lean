import Direct.AddressPromise

/-! Two prices. A light block gives a full unit of slack at its own price. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

def Dense (C B : Finset I) : Prop :=
  B.Nonempty ∧ B.card ≤ 2 * (B ∩ C).card

def cost (U V : Finset I) (p q : ℕ) (R : Finset I) :=
  p * (R ∩ U).card + q * (R ∩ V).card

theorem lighter (h : ¬Dense C (R ∩ U)) :
    2 * (R ∩ C ∩ U).card ≤ (R ∩ U).card ∧
    ((R ∩ U).Nonempty → 2 * (R ∩ C ∩ U).card < (R ∩ U).card) := by
  rw [inter_right_comm]
  by_cases ne : (R ∩ U).Nonempty
  · have small : 2 * (R ∩ U ∩ C).card < (R ∩ U).card :=
      Nat.lt_of_not_ge fun bad => h ⟨ne, bad⟩
    exact ⟨small.le, fun _ => small⟩
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem gap {p q b : ℕ} (hp : b ≤ p) (hq : b ≤ q) (sub : R ⊆ U ∪ V)
    (ne : R.Nonempty) (l : ¬Dense C (R ∩ U)) (r : ¬Dense C (R ∩ V)) :
    2 * cost U V p q (R ∩ C) + b ≤ cost U V p q R := by
  have x := Nat.mul_le_mul_left p (lighter l).1
  have y := Nat.mul_le_mul_left q (lighter r).1
  unfold cost
  rw [Nat.mul_add, Nat.mul_left_comm 2 p, Nat.mul_left_comm 2 q]
  obtain ⟨i, hi⟩ := ne
  rcases mem_union.mp (sub hi) with a|a
  · have z := Nat.mul_le_mul_left p ((lighter l).2 ⟨i, mem_inter.mpr ⟨hi, a⟩⟩)
    rw [Nat.mul_succ] at z
    omega
  · have z := Nat.mul_le_mul_left q ((lighter r).2 ⟨i, mem_inter.mpr ⟨hi, a⟩⟩)
    rw [Nat.mul_succ] at z
    omega

theorem cost_union (U V R S : Finset I) (p q : ℕ) :
    cost U V p q (R ∪ S) ≤ cost U V p q R + cost U V p q S := by
  have side (X : Finset I) : ((R ∪ S) ∩ X).card ≤ (R ∩ X).card + (S ∩ X).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have u := Nat.mul_le_mul_left p (side U)
  have v := Nat.mul_le_mul_left q (side V)
  rw [Nat.mul_add] at u v
  unfold cost
  omega

theorem step_cost (U V R : Finset I) (p q : ℕ) :
    cost U V (p+1) q R = cost U V p q R + (R ∩ U).card := by
  unfold cost
  rw [Nat.add_mul, one_mul]
  omega

/-- At two neighboring prices the two control parts together are
strictly cheaper than the first winner, measured at the first price. -/
theorem cheaper {p q : ℕ} (hp : U.card < p) (hq : U.card < q)
    (sub : R ⊆ U ∪ V) (ne : R.Nonempty) (l : ¬Dense C (R ∩ U)) (r : ¬Dense C (R ∩ V))
    (sub' : S ⊆ U ∪ V) (ne' : S.Nonempty) (l' : ¬Dense C (S ∩ U)) (r' : ¬Dense C (S ∩ V))
    (wins : cost U V (p+1) q S ≤ cost U V (p+1) q R) :
    cost U V p q ((R ∩ C) ∪ (S ∩ C)) < cost U V p q R := by
  have a := gap (b := U.card + 1) hp hq sub ne l r
  have b := gap (b := U.card + 1) hp hq sub' ne' l' r'
  have c := cost_union U V (R ∩ C) (S ∩ C) p q
  have d : (R ∩ U).card ≤ U.card := card_le_card inter_subset_right
  rw [step_cost, step_cost] at wins
  omega

end Direct.Sweep
