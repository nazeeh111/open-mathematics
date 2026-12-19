import ChosenMeetings
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marked support and the incidence estimate

These inequalities are stated with products rather than quotients. They
allow zero counts, a link with no events and an empty ground set.
-/
namespace IrvingLeather.Prefix.Selected
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem sum_square {α : Type*} (T : Finset α) (u : α → ℕ) :
    (∑ i ∈ T, u i)^2 ≤ #T * ∑ i ∈ T, (u i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) u

variable {n : ℕ} (π : ℕ → Equiv.Perm (Fin n)) (T : ℕ)
variable (keep : Label n → Label n → Prop)

theorem mass (init : π 0 = Equiv.refl (Fin n)) (m P : ℕ)
    (rows : (∑ a, #(W π T keep a n)) = n + 2*m)
    (cols : (∑ b, #(M π T keep b n)) = n + 2*m)
    (size : (∑ a, ∑ b ∈ W π T keep a n, #(support π T keep a b)) +
      (∑ b, ∑ a ∈ M π T keep b n, #(support π T keep a b)) = 2*n + 4*P) :
    4*m*(m+n) ≤ 3*n*P := by
  by_cases nz : n = 0
  · subst n
    simp [Label] at rows
    simp [rows]
  have p := selected_total π T init keep (fun _ => n) (fun _ => n)
    (fun _ => Nat.pos_of_ne_zero nz) (fun _ => Nat.pos_of_ne_zero nz)
    (fun _ _ _ => ⟨Nat.le_succ _,Nat.le_succ _⟩)
  rw [size] at p
  have l := sum_square univ (fun a => #(W π T keep a n))
  have r := sum_square univ (fun b => #(M π T keep b n))
  rw [rows,card_univ,Fintype.card_fin] at l
  rw [cols,card_univ,Fintype.card_fin] at r
  linarith only [Nat.mul_le_mul_left n p,l,r]

/-- Aggregation with a common ambient size N. The two counts B,C can
be the sizes of consecutive levels of the antichains of a finite order. -/
theorem incidence {α : Type*} (T : Finset α) (m P : α → ℕ) (N n k C : ℕ)
    (mass_each : ∀ i ∈ T, 4*m i*(m i+N) ≤ 3*N*P i)
    (count : ∑ i ∈ T, m i = k*C)
    (budget : ∑ i ∈ T, P i ≤ n*C) :
    4*k^2*C + 4*N*k*#T ≤ 3*N*n*#T ∨ C = 0 := by
  by_cases z : C = 0
  · exact Or.inr z
  left
  have s := sum_le_sum mass_each
  simp only [show ∀ i, 4*m i*(m i+N) = 4*(m i)^2+4*N*m i by intro i; ring,
    sum_add_distrib,← mul_sum,count] at s
  have sq := sum_square T m
  rw [count] at sq
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  linarith only [sq, Nat.mul_le_mul_left (#T) s, Nat.mul_le_mul_left (3*N*#T) budget]

theorem chain_incidence {α : Type*} (T : Finset α) (m P : α → ℕ) (n k C q z : ℕ)
    (each : ∀ i ∈ T, q*m i ≤ P i + z)
    (count : ∑ i ∈ T, m i = k*C)
    (budget : ∑ i ∈ T, P i ≤ n*C) :
    q*k*C ≤ n*C + z*#T := by
  have h := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,count,sum_const,show #T • z = #T*z by rfl] at h
  linarith only [h,budget]

#print axioms mass
#print axioms incidence
#print axioms chain_incidence
end
end IrvingLeather.Prefix.Selected
