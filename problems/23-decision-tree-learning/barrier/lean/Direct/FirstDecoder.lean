import Direct.FirstBoxes

/-! Finite path-decoding bounds for exact and tolerant completion. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Product

variable {n q Q j d k r L : ℕ} {p α β : ℚ}

variable (X : Finset (Word q Q)) (A : Word q Q → Point n)
    (C : Word q Q → Fin q → Finset (Fin Q))

/-- Each local signal can use an arbitrary Boolean event. The arrays
are indexed after choosing the forbidden list for each row. -/
theorem tolerant
    (F : Word q Q → Fin q → Point n → Prop)
    (lo : 0 ≤ p) (hi : p ≤ 1) (mass : 1/2 ≤ (1-p)^j) (jp : 0 < j)
    (size : ∀ x ∈ X, ∀ i, (C x i).card ≤ L)
    (len : ∀ x ∈ X, (A x).card ≤ d)
    (sig : ∀ x ∈ X, ∀ i, α ≤ density (A x) (F x i))
    (budget : Rules.Budget n d k r) (err : 0 ≤ β)
    (leak : ∀ x ∈ X, ∀ i, ∀ y ∈ X, y i ∉ C x i →
      (1/2 : ℚ)^(A y).card * density (A y) (F x i) ≤ (1/2 : ℚ)^(A x).card * β)
    (safe : 0 ≤ α - (1/2 : ℚ)^n*r - k*β) :
    (X.card : ℚ)^j * ((p^d)^j * (α - (1/2 : ℚ)^n*r - k*β)^q) ≤ ((L : ℚ)^q)^j := by
  apply boxes X A C lo hi mass jp safe size len
  intro x hx i
  let Y := rivals X C x i
  have width : ∀ y ∈ Y, (A y).card ≤ d := fun y hy => len y (mem_filter.mp hy).1
  exact residual (A x) (F x i) (sig x hx i) Y A width err
    (fun y hy => leak x hx i y (mem_filter.mp hy).1 (mem_filter.mp hy).2) budget

/-- Exact completion, without an approximation charge. -/
theorem clean
    (F : Word q Q → Fin q → Point n → Prop)
    (lo : 0 ≤ p) (hi : p ≤ 1) (mass : 1/2 ≤ (1-p)^j) (jp : 0 < j)
    (size : ∀ x ∈ X, ∀ i, (C x i).card ≤ L)
    (len : ∀ x ∈ X, (A x).card ≤ d)
    (sig : ∀ x ∈ X, ∀ i, α ≤ density (A x) (F x i))
    (safe : 0 ≤ α)
    (zero : ∀ x ∈ X, ∀ i, ∀ y ∈ X, y i ∉ C x i →
      ∀ U, A y ⊆ U → ¬ F x i U) :
    (X.card : ℚ)^j * ((p^d)^j * α^q) ≤ ((L : ℚ)^q)^j := by
  apply boxes X A C lo hi mass jp safe size len
  intro x hx i
  apply le_trans (sig x hx i)
  apply chance_mono (by norm_num) (by norm_num)
  intro T hit y hy holds
  exact zero x hx i y (mem_filter.mp hy).1 (mem_filter.mp hy).2 _ holds hit

/-- Even if the pins lie on different numbers of coordinates, a common
bound on their conditional error gives the required charge. -/
theorem leak_of_error {A B : Point n} (len : A.card ≤ d)
    {F : Point n → Prop} (err : density B F ≤ β) :
    (1/2 : ℚ)^B.card * density B F ≤ (1/2 : ℚ)^A.card * ((2:ℚ)^d*β) := by
  have beta := (density_pos B F).trans err
  have one : (1/2 : ℚ)^B.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have le := small_power (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) len
  calc
    _ ≤ 1 * β := mul_le_mul one err (density_pos _ _) (by norm_num)
    _ = (1/2 : ℚ)^d * ((2:ℚ)^d*β) := by rw [←mul_assoc,←mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right le (mul_nonneg (by positivity) beta)
end Product

end Direct.First
