import Std.Tactic

namespace LOCC.SpinGram

/-- The diagonal product minus the weighted squared norms of the three
    off-diagonal Gram entries. -/
def cubic (g₀ g₁ g₂ n₀₁ n₀₂ n₁₂ : Int) : Int :=
  g₀ * g₁ * g₂ - g₀ * n₁₂ - g₁ * n₀₂ - g₂ * n₀₁

theorem cubic_of_zero_pair_minors
    (g₀ g₁ g₂ n₀₁ n₀₂ n₁₂ : Int)
    (minor₀₁ : g₀ * g₁ = n₀₁) (minor₀₂ : g₀ * g₂ = n₀₂)
    (minor₁₂ : g₁ * g₂ = n₁₂) :
    cubic g₀ g₁ g₂ n₀₁ n₀₂ n₁₂ = -2 * (g₀ * g₁ * g₂) := by
  have double : -2 * (g₀ * g₁ * g₂) =
      -((g₀ * g₁ * g₂) + (g₀ * g₁ * g₂)) := by omega
  simp only [cubic, ← minor₀₁, ← minor₀₂, ← minor₁₂, double]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem cubic_negative_of_positive_diagonal
    (g₀ g₁ g₂ n₀₁ n₀₂ n₁₂ : Int)
    (d₀ : 0 < g₀) (d₁ : 0 < g₁) (d₂ : 0 < g₂)
    (minor₀₁ : g₀ * g₁ = n₀₁) (minor₀₂ : g₀ * g₂ = n₀₂)
    (minor₁₂ : g₁ * g₂ = n₁₂) :
    cubic g₀ g₁ g₂ n₀₁ n₀₂ n₁₂ < 0 := by
  rw [cubic_of_zero_pair_minors _ _ _ _ _ _ minor₀₁ minor₀₂ minor₁₂]
  have product := Int.mul_pos (Int.mul_pos d₀ d₁) d₂
  omega

structure VectorThree where
  x : Int
  y : Int
  z : Int

def dot (a b : VectorThree) : Int := a.x * b.x + a.y * b.y + a.z * b.z

def cross (a b : VectorThree) : VectorThree :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def determinant (a b c : VectorThree) : Int :=
  a.x * (b.y * c.z - b.z * c.y) -
    a.y * (b.x * c.z - b.z * c.x) + a.z * (b.x * c.y - b.y * c.x)

structure Quaternion where
  real : Int
  imaginary : VectorThree

def imaginaryQuaternion (v : VectorThree) : Quaternion := ⟨0, v⟩

def conjugate (q : Quaternion) : Quaternion :=
  ⟨q.real, ⟨-q.imaginary.x, -q.imaginary.y, -q.imaginary.z⟩⟩

def multiply (a b : Quaternion) : Quaternion :=
  let c := cross a.imaginary b.imaginary
  ⟨a.real * b.real - dot a.imaginary b.imaginary,
    ⟨a.real * b.imaginary.x + a.imaginary.x * b.real + c.x,
      a.real * b.imaginary.y + a.imaginary.y * b.real + c.y,
      a.real * b.imaginary.z + a.imaginary.z * b.real + c.z⟩⟩

/-- The sign of the scalar part uses the order a,c,conj(b) in the Gram
    cycle and the usual orientation i*j=k. -/
theorem imaginary_gram_cycle_real (a b c : VectorThree) :
    (multiply (multiply (imaginaryQuaternion a) (imaginaryQuaternion c))
      (conjugate (imaginaryQuaternion b))).real = -determinant a b c := by
  simp only [multiply, imaginaryQuaternion, conjugate, dot, cross, determinant,
    Int.zero_mul, Int.mul_zero, Int.zero_add, Int.zero_sub, Int.sub_mul, Int.mul_sub,
    Int.mul_neg, Int.neg_neg]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

end LOCC.SpinGram
