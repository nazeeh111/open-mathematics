import Mathlib.Algebra.Ring.Hom.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The elimination at one frequency and the final integral comparison. -/

namespace Balance.Rotation
section Elimination
variable {K : Type*} [CommRing K] (σ : K →+* K)

def magnitude (u : K) : K := u * σ u
def det (a c : K) : K := σ a * c - a * σ c
def triple (a b : K) : K := a * (a+b) * σ b

theorem eliminate (z a b e f : K)
    (ha : magnitude σ (z+a) - magnitude σ z = e)
    (hc : magnitude σ (z+(a+b)) - magnitude σ z = f) :
    det σ a (a+b) * z = triple σ a b + (a+b)*e-a*f := by
  rw [← ha,← hc]
  simp only [det,triple,magnitude,map_add]
  ring

theorem shift_eliminate (z a b h e f : K)
    (ha : magnitude σ (z+a) - magnitude σ z = e)
    (hc : magnitude σ (z+(a+b)) - magnitude σ z = f) :
    det σ a (a+b) * (z+h) =
      triple σ a b + det σ a (a+b) * h + (a+b)*e-a*f := by
  rw [mul_add,eliminate σ z a b e f ha hc]
  ring

theorem fourth (z y d q t r e : K)
    (hi : d*z = q+r) (hj : d*y = t+r)
    (he : magnitude σ y - magnitude σ z = e) :
    magnitude σ t - magnitude σ q =
      magnitude σ d * e - (t-q)*σ r - r*(σ t-σ q) := by
  have hm (x : K) : magnitude σ (d*x) = magnitude σ d * magnitude σ x := by
    simp only [magnitude,map_mul]; ring
  have h : magnitude σ d * e = magnitude σ (t+r) - magnitude σ (q+r) := by
    rw [← hi,← hj,hm,hm,← he,mul_sub]
  rw [h]
  simp only [magnitude,map_add]
  ring

end Elimination

lemma integer_gap (d n : ℤ) (hn : 0 < n) (h : n*d < n) (h' : -n < n*d) : d = 0 := by
  have up : d < 1 := by
    by_contra he
    have := mul_le_mul_of_nonneg_left (le_of_not_gt he) hn.le
    linarith
  have lo : -1 < d := by
    by_contra he
    have := mul_le_mul_of_nonneg_left (le_of_not_gt he) hn.le
    linarith
  omega

/-- If the maximum error is integral and its scaled bound is less than one,
it vanishes. Here x is the one-norm of the shifted integral convolution. -/
theorem equal_autocorrelation (n m x a b d : ℤ) (hm : 2 ≤ m) (hn : 64*m^6 ≤ n)
    (ha : x ≤ a) (hb : b ≤ m^5)
    (hzero : n*(a-b) ≤ 4*m^4+4*m*(x+m^3))
    (he : n*d ≤ 4*m^4+4*m*(x+m^3))
    (he' : -(n*d) ≤ 4*m^4+4*m*(x+m^3)) : d = 0 := by
  have h₀ : 0 < m := by omega
  have h₁ : 0 < m^2 := pow_pos h₀ _
  have h₂ : 0 < m^3 := pow_pos h₀ _
  have h₃ : 0 < m^4 := pow_pos h₀ _
  have h₄ : 1 ≤ m^5 := by have := pow_pos h₀ 5; omega
  have h₅ : m^4 ≤ m^6 := by
    linarith only [mul_nonneg h₃.le (show 0 ≤ m^2-1 by omega)]
  have h₆ : m ≤ m^6 := by
    linarith only [mul_nonneg h₀.le (sub_nonneg.mpr h₄)]
  have hn' : 0 < n := by omega
  have hx : x ≤ 2*m^5 := by
    by_contra h
    have pos := mul_nonneg (show 0 ≤ n-4*m by omega) (show 0 ≤ x-2*m^5 by omega)
    have hp := mul_le_mul_of_nonneg_left (show x-m^5 ≤ a-b by omega) hn'.le
    have hz := mul_nonneg hn'.le (sub_nonneg.mpr h₄)
    linarith only [pos,hp,hz,hzero,hn,h₅,h₃]
  have hy := mul_le_mul_of_nonneg_left hx h₀.le
  have hlt : 4*m^4+4*m*(x+m^3) < n := by linarith only [hy,h₅,h₃,hn]
  exact integer_gap d n hn' (by omega) (by omega)

end Balance.Rotation
