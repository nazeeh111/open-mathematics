import Direct.SliceTernary
import Direct.SliceTotal
import Direct.SliceLevels

/-! Independent consumers of the signed interpolation and scheduling theorems. -/

open Finset Direct.Slice
open scoped Classical
noncomputable section
namespace CheckSlice

variable {X R I : Type} [DecidableEq X] [Fintype X] [Ring R]
    {H Z : I → Finset X} {J : Finset I} {a M t : ℕ}
    {w : I → R} {p : X → ℕ} {A B : Finset (Finset X)}

theorem cover (on : ∀ x, 1 ≤ p x) (pos : 1 ≤ M)
    (cost : (∑ j ∈ J, ∏ x ∈ H j ∪ Z j, p x) ≤ M)
    (low : ∀ x ∈ A, ∃ P ⊆ x, P.card ≤ a ∧
      ∀ y, P ⊆ y → y ⊆ x → expansion J H Z w y ≠ 0)
    (high : ∀ P ∈ B, P.card ≤ a ∧ ∀ y, P ⊆ y → expansion J H Z w y = 0) :
    ∃ D : Finset (Finset X),
      (∀ x ∈ A, ∃ Y ∈ D, x ⊆ Y) ∧
      (∀ Y ∈ D, ∀ P ∈ B, ¬P ⊆ Y) ∧
      (∑ Y ∈ D, (∏ x ∈ Yᶜ, p x)^9) ≤ (8*M)^(exponent a) :=
  interpolation on pos cost low high

theorem preceding (pos : 1 ≤ M) (cost : J.card ≤ M)
    (low : ∀ x ∈ A, ∃ P ⊆ x, P.card ≤ a ∧
      ∀ y, P ⊆ y → y ⊆ x → expansion J H Z w y ≠ 0)
    (high : ∀ P ∈ B, P.card ≤ a ∧ ∀ y, P ⊆ y → expansion J H Z w y = 0)
    (final : ∀ x ∈ A, ∀ y, x ⊆ y → (∀ P ∈ B, ¬P ⊆ y) → x = y) :
    A.card ≤ (8*M)^(exponent a) :=
  last_two pos cost low high final

theorem steps (r : ℕ → ℕ) (inc : ∀ i, i < t → r i < r (i+1))
    (upper : r t ≤ t) : ∀ j, j ≤ t → r j = j :=
  must_hit r inc upper

theorem nonzero (u : Six) (hu : u.full = true) : u.coeff ≠ 0 :=
  (Six.sign u hu).1

theorem between {u v w : Six} (a : Six.ordered u v) (b : Six.ordered v w)
    (hu : u.full = true) (hv : v.full = true) (hw : w.full = true)
    (e : u.coeff = v.coeff) (f : v.coeff = w.coeff) :
    v = u ∨ v = w :=
  Six.interval a b hu hv hw e f

variable {P L : Type} [DecidableEq P] {v : P → ℕ}
    {leaves : Finset L} {F : Finset (Finset P)} {Q D k V : ℕ}
    {side : L → ℕ} {marks : L → Finset P}
    {price bill : Finset P → ℕ}

theorem weighted (size : ∀ s ∈ F, s.card ≤ 3)
    (pri : ∀ j ∈ leaves, ∀ i ∈ marks j, 2 ≤ v i)
    (cap : (∑ j ∈ leaves, side j * ∏ i ∈ marks j, v i) ≤ 2*k*V) :
    (∑ s ∈ F, massAt leaves side marks s * ∏ i ∈ s, v i) ≤ 16*k*V :=
  weighted_sum size pri cap

theorem charge (power : 1 ≤ Q) (size : ∀ s ∈ F, s.card ≤ 3)
    (pri : ∀ j ∈ leaves, ∀ i ∈ marks j, 2 ≤ v i)
    (cap : (∑ j ∈ leaves, side j * ∏ i ∈ marks j, v i) ≤ 2*k*V)
    (fee : ∀ s ∈ F, 2^(price s) ≤ (∏ i ∈ s, v i)^9)
    (cov : ∀ s ∈ F, bill s ≤ 2*D*(16*massAt leaves side marks s)^Q) :
    (∑ s ∈ F, 2^(Q*price s)*bill s) ≤ D*(2048*k*V)^(9*Q) :=
  total power size pri cap fee cov

end CheckSlice
