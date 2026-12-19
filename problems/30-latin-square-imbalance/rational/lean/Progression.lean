import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FieldSimp

/-!
Phase reduction on a progression, the integer frequencies after
sieving, the linear combination at resonance, and a size calculation
for the progression representation of the exchanges.
-/

namespace Balance.Inversion

/-- The inverse of p may be taken modulo b even when b and q are
not coprime. The assumptions write out two integer congruences. -/
theorem adjusted_phase {p q b D h k l pinv t : ℤ}
    (hq : h*q = D+k*p) (hp : p*pinv = 1+b*t) (hl : b ∣ l*q) :
    b ∣ l*(k + D*pinv) := by
  obtain ⟨z,hz⟩ := hl
  refine ⟨pinv*h*z - l*k*t, ?_⟩
  calc
    _ = pinv*h*(l*q) - l*k*(p*pinv - 1) := by
      rw [show D = h*q-k*p by omega]
      ring
    _ = _ := by rw [hz,hp]; ring

/-- The signed harmonic after multiplying by a sieve step. -/
theorem integer_frequency {b a m step bound : ℤ}
    (hb : 0 < b) (hs : 0 < step)
    (ht : step ≤ m*b) (ha : a ≠ 0) (hw : |a| ≤ bound)
    (hd : b ∣ a*step) :
    ∃ j : ℤ, j ≠ 0 ∧ a*step = b*j ∧ |j| ≤ m*bound := by
  obtain ⟨j,hj⟩ := hd
  refine ⟨j, ?_, hj, ?_⟩
  · intro he
    have hn := mul_ne_zero ha hs.ne'
    exact hn (by rw [hj, he, mul_zero])
  · apply le_of_mul_le_mul_left _ hb
    calc
      _ = |a| * step := by
        have hp := congrArg (fun t : ℤ => |t|) hj
        simp only [abs_mul,abs_of_pos hb,abs_of_pos hs] at hp
        exact hp.symm
      _ ≤ bound * (m*b) := mul_le_mul hw ht hs.le ((abs_nonneg _).trans hw)
      _ = _ := by ring

theorem resonance_imaginary (u v x y cosine sine : ℝ) :
    x*(-u*sine + v*sine) + y*(u*cosine + v*cosine) =
       y*(u+v)*cosine - x*(u-v)*sine := by ring

theorem progression_budget (N : ℝ) :
    N^28 * N^8 * N * N^7 * N^12 = N^56 := by ring

theorem box_scaling (C W : ℝ) (hc : 0 < C) (hw : 0 < W) :
    W/(C*W) = 1/C ∧ W*(4*(C^2*W^2))^3 = 64*C^6*W^7 := by
  constructor
  · field_simp
    exact mul_comm _ _
  · ring

end Balance.Inversion
