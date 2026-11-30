import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace LOCC.SpinSchur

structure Quaternion where
  re : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

def conjugate (a : Quaternion) : Quaternion := ⟨a.re, -a.i, -a.j, -a.k⟩

def mul (a b : Quaternion) : Quaternion :=
  ⟨a.re*b.re - a.i*b.i - a.j*b.j - a.k*b.k,
    a.re*b.i + a.i*b.re + a.j*b.k - a.k*b.j,
    a.re*b.j - a.i*b.k + a.j*b.re + a.k*b.i,
    a.re*b.k + a.i*b.j - a.j*b.i + a.k*b.re⟩

def normSq (a : Quaternion) : ℝ := a.re^2 + a.i^2 + a.j^2 + a.k^2

def scale (g : ℝ) (a : Quaternion) : Quaternion :=
  ⟨g*a.re, g*a.i, g*a.j, g*a.k⟩

def sub (a b : Quaternion) : Quaternion :=
  ⟨a.re-b.re, a.i-b.i, a.j-b.j, a.k-b.k⟩

/-- The scaled two-by-two Schur determinant factors as the pivot times
    the Moore cubic for arbitrary real quaternionic Gram entries. -/
theorem schur_cubic (g₀ g₁ g₂ : ℝ) (a b c : Quaternion) :
    (g₀*g₁ - normSq a) * (g₀*g₂ - normSq b) - normSq (sub (scale g₀ c) (mul (conjugate a) b)) =
      g₀ * (g₀*g₁*g₂ - g₀*normSq c - g₁*normSq b - g₂*normSq a +
        2*(mul (mul a c) (conjugate b)).re) := by
  simp only [normSq, sub, scale, mul, conjugate]
  ring

def plus (a b : Quaternion) : Quaternion :=
  ⟨a.re + b.re, a.i + b.i, a.j + b.j, a.k + b.k⟩

structure Column where
  first : Quaternion
  second : Quaternion

def inner (x y : Column) : Quaternion :=
  plus (mul (conjugate x.first) y.first) (mul (conjugate x.second) y.second)

def lengthSquared (x : Column) : ℝ := normSq x.first + normSq x.second

set_option maxHeartbeats 0 in
/-- Moore's cubic vanishes for the Gram matrix of any three quaternionic
    two-component columns. The order of the Gram cycle is a₀₁ a₁₂ conj(a₀₂). -/
theorem gram_cubic (x y z : Column) :
    let g₀ := lengthSquared x
    let g₁ := lengthSquared y
    let g₂ := lengthSquared z
    let a := inner x y
    let b := inner x z
    let c := inner y z
    g₀*g₁*g₂ - g₀*normSq c - g₁*normSq b - g₂*normSq a +
      2*(mul (mul a c) (conjugate b)).re = 0 := by
  simp only [lengthSquared, inner, plus, conjugate, mul, normSq]
  ring

#print axioms schur_cubic
#print axioms gram_cubic

end LOCC.SpinSchur
