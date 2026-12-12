import Mathlib.Data.ZMod.Basic

/-! Kernel-checked small certificates for the Jacobi-sum argument.
The size of each finite test below is explicit. No native evaluator is used.
-/
namespace Legendre.Jacobi

def c : List ℤ :=
  [23603,8259,2537,57267,13211,26066,51738,18006,61458,
   52658,43997,34288,39536,40039,16969,37343,9096,-11781]

def sign (i : ℕ) : ℤ := if i % 37 ≤ 18 then 1 else -1

def weighted (i : ℕ) : ℤ :=
  (List.range 18).foldl (fun s j => s + c[j]! * sign (i*(j+1))) 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weights : ∀ i : Fin 18,
    weighted (i.val+1) = (if i.val = 0 then 524290 else 0) ∧
    (c[i.val]!+3*((i.val:ℤ)+1)^31)%37 = 0 := by decide

def component (m j : ℕ) : ℕ := (m / 2^j) % 2

def value (m : ℕ) : ℕ :=
  ((List.range 9).foldl (fun s j => s + component m j * 9^j) 0) % 37

def periodic (m : ℕ) : Prop :=
  ∀ j : Fin 9, component m j.val = component m ((j.val+3)%9)

instance (m : ℕ) : Decidable (periodic m) := by unfold periodic; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem maskTest : ∀ b : Fin 512,
    (value b.val = 0 ↔ periodic b.val) ∧ (periodic b.val ↔ b.val%73 = 0) := by decide

theorem period_three (m : ℕ) (bound : m < 512) (vanish : value m = 0) :
    ∀ j : Fin 9, component m j.val = component m ((j.val+3)%9) :=
  (maskTest ⟨m,bound⟩).1.mp vanish

end Legendre.Jacobi
