import Direct.FanLens

/-! Multiaffine extensions, pinning and the uniqueness of a Boolean table. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 2000000

variable {I : Type} [DecidableEq I]

abbrev Point (I : Type) := I → ℂ

def flat (P : Point I → ℂ) : Prop :=
  ∀ (z : Point I) (i : I), P z =
    (1-z i) * P (Function.update z i 0) + z i * P (Function.update z i 1)

def bits (x : Input I) : Point I := fun i => if x i then 1 else 0

def bad [Fintype I] (z : Point I) : Finset I :=
  univ.filter fun i => z i ≠ 0 ∧ z i ≠ 1

variable [Fintype I]

theorem pin_small {z : Point I} {i : I} (hi : i ∈ bad z) (b : ℂ)
    (hb : b = 0 ∨ b = 1) : (bad (Function.update z i b)).card < (bad z).card := by
  apply card_lt_card
  constructor
  · intro j hj
    have ne : j ≠ i := by
      intro eq
      subst j
      rcases hb with rfl|rfl <;> simp [bad] at hj
    simpa [bad,Function.update_of_ne ne] using hj
  · intro h
    have p := h hi
    rcases hb with rfl|rfl <;> simp [bad] at p

theorem extend_zero (P : Point I → ℂ) (hp : flat P) (h : ∀ x, P (bits x) = 0)
    (z : Point I) : P z = 0 := by
  suffices ∀ n, ∀ y : Point I, (bad y).card ≤ n → P y = 0 from this _ z le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases e : (bad x).Nonempty
    · obtain ⟨i,hi⟩ := e
      rw [hp x i,ih _ (lt_of_lt_of_le (pin_small hi 0 (.inl rfl)) hx) _ le_rfl,
        ih _ (lt_of_lt_of_le (pin_small hi 1 (.inr rfl)) hx) _ le_rfl]
      simp
    have good : x = bits (fun i => decide (x i = 1)) := by
      funext i
      by_cases a : x i = 1
      · simp [bits,a]
      have b : x i = 0 := by
        by_contra no
        exact e ⟨i,by simp [bad,a,no]⟩
      simp [bits,b]
    exact (congrArg P good).trans (h _)

theorem extend_unique (P Q : Point I → ℂ) (hp : flat P) (hq : flat Q)
    (h : ∀ x, P (bits x) = Q (bits x)) (z : Point I) :
    P z = Q z := by
  apply sub_eq_zero.mp
  refine extend_zero (fun y => P y - Q y) ?_ (fun x => sub_eq_zero.mpr (h x)) z
  intro y i
  dsimp only
  rw [hp y i,hq y i]
  ring

omit [Fintype I] in
theorem flat_fixed {P : Point I → ℂ} (hp : flat P) (i : I) (c : ℂ) :
    flat (fun y => P (Function.update y i c)) := by
  intro z j
  dsimp only
  by_cases e : i = j
  · subst i
    simp only [Function.update_idem]
    ring
  rw [hp (Function.update z i c) j,Function.update_of_ne (Ne.symm e),
    Function.update_comm (Ne.symm e),Function.update_comm (Ne.symm e)]

end Direct.Fan
