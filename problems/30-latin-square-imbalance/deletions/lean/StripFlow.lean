import Balance
import Mathlib.Data.Real.Basic

/-! Cut balance for the simultaneous transfers and the resulting rank table. -/

namespace Balance.StripFlow
open Finset
variable {I : Type} [Fintype I] {n : ℕ}

def before (v j : ℕ) : ℤ := if v < j then 1 else 0

def flow (v w j : ℕ) : ℤ :=
  if v+1 = w ∧ w = j then 1 else if w+1 = v ∧ v = j then -1 else 0

theorem one_transfer (v w j : ℕ) (h₁ : v ≤ w+1) (h₂ : w ≤ v+1) :
    before v j - before w j = flow v w j := by
  unfold before flow
  split_ifs <;> omega

def count (x : I → ℕ) (j : ℕ) := ∑ i, before (x i) j

theorem net (x y : I → ℕ) (j : ℕ) (quota : ℤ)
    (h₁ : ∀ i, x i ≤ y i + 1) (h₂ : ∀ i, y i ≤ x i + 1)
    (h : ∑ i, flow (x i) (y i) j = count x j - quota) :
    count y j = quota := by
  have e : count x j - count y j = ∑ i, flow (x i) (y i) j := by
    rw [count, count, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => one_transfer _ _ _ (h₁ i) (h₂ i))
  linarith

theorem multiplicity (x : I → ℕ) (j : ℕ) :
    (∑ i, if x i = j then (1 : ℤ) else 0) = count x (j+1) - count x j := by
  rw [count, count, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold before
  split_ifs <;> omega

/-- Two sides of the same layer graph. Column demands have the reversed sign. -/
theorem regular (x y : Fin n → Fin n → ℕ) (q : ℕ → ℤ)
    (h₁ : ∀ i k, x i k ≤ y i k + 1) (h₂ : ∀ i k, y i k ≤ x i k + 1)
    (row : ∀ i j, ∑ k, flow (x i k) (y i k) j = count (x i) j - q j)
    (col : ∀ k j, -(∑ i, flow (x i k) (y i k) j) = q j - count (fun i => x i k) j)
    (j : ℕ) :
    (∀ i, (∑ k, if y i k = j then (1 : ℤ) else 0) = q (j+1) - q j) ∧
    (∀ k, (∑ i, if y i k = j then (1 : ℤ) else 0) = q (j+1) - q j) := by
  constructor
  · intro i
    rw [multiplicity, net _ _ _ _ (h₁ i) (h₂ i) (row i (j+1)),
        net _ _ _ _ (h₁ i) (h₂ i) (row i j)]
  · intro k
    have h (t : ℕ) : count (fun i => y i k) t = q t := by
      apply net (fun i => x i k) _ _ _ (fun i => h₁ i k) (fun i => h₂ i k)
      linarith [col k t]
    rw [multiplicity (fun i => y i k), h, h]

/-- Matching colors only have to be distinct locally within each layer. -/
theorem latin (P : Fin n → Fin n → Fin n) (layer : Fin n → Fin n → ℕ)
    (band : Fin n → ℕ) (ok : ∀ i j, band (P i j) = layer i j)
    (row : ∀ i j k, layer i j = layer i k → P i j = P i k → j = k)
    (col : ∀ i j k, layer i k = layer j k → P i k = P j k → i = j) :
    IsLatin P := by
  constructor
  · intro i
    apply Finite.injective_iff_bijective.mp
    intro j k h
    exact row i j k (by rw [← ok, ← ok, h]) h
  · intro k
    apply Finite.injective_iff_bijective.mp
    intro i j h
    change P i k = P j k at h
    exact col i j k (by rw [← ok, ← ok, h]) h

theorem expansion (a b w e : ℝ) (hs : 0 ≤ a+b)
    (he : e ≤ w/12) (quotient : ℝ)
    (hq : 2*w*a*b ≤ quotient*(w*(a+b)/2)) (hn : 0 < quotient) :
    (w-e)*(a+b) - (2*w*a*b/quotient + e*(a+b)) ≥ w*(a+b)/3 := by
  have h := (div_le_iff₀ hn).mpr (show 2*w*a*b ≤ w*(a+b)/2*quotient by
    rw [mul_comm _ quotient]; exact hq)
  linarith [mul_le_mul_of_nonneg_right he hs]

end Balance.StripFlow
