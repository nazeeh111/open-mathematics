import Std.Tactic

namespace LOCC

/-- Entrywise Hermitian symmetry in real/imaginary coordinates. -/
structure HermitianCoordinates (α : Type) [Zero α] [Neg α] (r : Nat) where
  re : Fin r → Fin r → α
  im : Fin r → Fin r → α
  re_symm : ∀ i j, re i j = re j i
  im_skew : ∀ i j, im i j = -im j i
  im_diag : ∀ i, im i i = 0

theorem HermitianCoordinates.ext [Zero α] [Neg α] {a b : HermitianCoordinates α r}
    (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a
  cases b
  cases hr
  cases hi
  rfl

/-- Store real entries on and above the diagonal and imaginary entries below it. -/
def encode [Zero α] [Neg α] (a : HermitianCoordinates α r) :
    Fin r → Fin r → α :=
  fun i j => if i ≤ j then a.re i j else a.im j i

/-- Reconstruct all entries from one scalar at each of the r × r coordinates. -/
def decode [Zero α] [Neg α] (neg_zero : -(0 : α) = 0)
    (neg_neg : ∀ a : α, -(-a) = a) (x : Fin r → Fin r → α) :
    HermitianCoordinates α r where
  re i j := if i ≤ j then x i j else x j i
  im i j := if i < j then x j i else if j < i then -x i j else 0
  re_symm i j := by
    by_cases he : i = j
    · subst j
      rfl
    · have h : i < j ∨ j < i := by omega
      rcases h with h | h
      · have h₁ : i ≤ j := by omega
        have h₂ : ¬ j ≤ i := by omega
        simp [h₁, h₂]
      · have h₁ : ¬ i ≤ j := by omega
        have h₂ : j ≤ i := by omega
        simp [h₁, h₂]
  im_skew i j := by
    by_cases he : i = j
    · subst j
      simp [neg_zero]
    · have h : i < j ∨ j < i := by omega
      rcases h with h | h
      · have h₂ : ¬ j < i := by omega
        simp [h, h₂, neg_neg]
      · have h₂ : ¬ i < j := by omega
        simp [h, h₂]
  im_diag i := by simp

theorem encode_decode [Zero α] [Neg α] (neg_zero : -(0 : α) = 0)
    (neg_neg : ∀ a : α, -(-a) = a) (x : Fin r → Fin r → α) :
    encode (decode neg_zero neg_neg x) = x := by
  funext i j
  by_cases h : i ≤ j
  · simp [encode, decode, h]
  · have h' : j < i := by omega
    simp [encode, decode, h, h']

theorem decode_encode [Zero α] [Neg α] (neg_zero : -(0 : α) = 0)
    (neg_neg : ∀ a : α, -(-a) = a) (a : HermitianCoordinates α r) :
    decode neg_zero neg_neg (encode a) = a := by
  have hr : (decode neg_zero neg_neg (encode a)).re = a.re := by
    funext i j
    by_cases h : i ≤ j
    · simp [encode, decode, h]
    · have h' : j ≤ i := by omega
      simpa [encode, decode, h, h'] using a.re_symm j i
  have hi : (decode neg_zero neg_neg (encode a)).im = a.im := by
    funext i j
    rcases (show i < j ∨ j < i ∨ i = j by omega) with h | h | h
    · have h' : ¬ j ≤ i := by omega
      simp [encode, decode, h, h']
    · have h' : ¬ i < j := by omega
      have h'' : ¬ i ≤ j := by omega
      simpa [encode, decode, h, h', h''] using (a.im_skew i j).symm
    · subst j
      simpa [decode] using (a.im_diag i).symm
  exact HermitianCoordinates.ext hr hi

/-- Rank three is the first rank with more than seven scalar coordinates. -/
theorem seven_constraint_threshold (r : Nat) : 7 < r * r ↔ 3 ≤ r := by
  constructor
  · intro h
    have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
    rcases hc with h₀ | h₁ | h₂ | h₃
    · simp [h₀] at h
    · simp [h₁] at h
    · simp [h₂] at h
    · exact h₃
  · intro h
    have h₁ := Nat.mul_le_mul h h
    omega

/-- A Hermitian array of rank at least two has more than three scalar coordinates. -/
theorem three_constraint_threshold (r : Nat) : 3 < r * r ↔ 2 ≤ r := by
  constructor
  · intro h
    have hc : r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
    rcases hc with h₀ | h₁ | h₂
    · simp [h₀] at h
    · simp [h₁] at h
    · exact h₂
  · intro h
    have h₁ := Nat.mul_le_mul h h
    omega

end LOCC
