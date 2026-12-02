import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/TwoPort.lean` in a project with the pinned
mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.TwoPort

abbrev Point (F : Type) := F × F

variable {F : Type} [Field F]

def det (d e : Point F) : F := d.1 * e.2 - d.2 * e.1

/-- The terminal difference is βe−αd. The nonzero determinant condition
used below is independence of the two prescribed plane directions. -/
def alpha (d e p q : Point F) : F := -det (q - p) e / det d e

def beta (d e p q : Point F) : F := det d (q - p) / det d e

theorem terminal_difference (d e p q : Point F) (h : det d e ≠ 0) :
    q - p = beta d e p q • e - alpha d e p q • d := by
  apply Prod.ext
  · change q.1 - p.1 = beta d e p q * e.1 - alpha d e p q * d.1
    unfold beta alpha
    field_simp [h]
    change (q.1 - p.1) * (d.1 * e.2 - d.2 * e.1) =
      (d.1 * (q.2 - p.2) - d.2 * (q.1 - p.1)) * e.1 +
        ((q.1 - p.1) * e.2 - (q.2 - p.2) * e.1) * d.1
    ring
  · change q.2 - p.2 = beta d e p q * e.2 - alpha d e p q * d.2
    unfold beta alpha
    field_simp [h]
    change (q.2 - p.2) * (d.1 * e.2 - d.2 * e.1) =
      (d.1 * (q.2 - p.2) - d.2 * (q.1 - p.1)) * e.2 +
        ((q.1 - p.1) * e.2 - (q.2 - p.2) * e.1) * d.2
    ring

def normalized (d e p q x : Point F) : Point F :=
  x - p + alpha d e p q • d

def place (d e p q z : Point F) (t : F) (x : Point F) : Point F :=
  z + t • normalized d e p q x

theorem place_eq_scaled_translate (d e p q z : Point F) (t : F) (x : Point F) :
    place d e p q z t x = t • x + (z + t • (alpha d e p q • d - p)) := by
  simp only [place, normalized, smul_add, smul_sub]
  abel

theorem place_p (d e p q z : Point F) (t : F) :
    place d e p q z t p = z + (t * alpha d e p q) • d := by
  simp [place, normalized, smul_smul]

theorem place_q (d e p q z : Point F) (t : F) (h : det d e ≠ 0) :
    place d e p q z t q = z + (t * beta d e p q) • e := by
  simp only [place, normalized, terminal_difference d e p q h, sub_add_cancel, smul_smul]

/-- Uniform scaling multiplies every displacement by the same scalar. -/
theorem place_sub (d e p q z : Point F) (t : F) (x y : Point F) :
    place d e p q z t x - place d e p q z t y = t • (x - y) := by
  simp only [place_eq_scaled_translate, smul_sub]
  abel

theorem place_injective (d e p q z : Point F) (t : F) (ht : t ≠ 0) :
    Function.Injective (place d e p q z t) := by
  intro x y hxy
  have h : t • (x - y) = 0 := by
    rw [← place_sub d e p q z t x y, hxy, sub_self]
  have hx := congrArg (fun v : Point F => t⁻¹ • v) h
  exact sub_eq_zero.mp (by simpa [smul_smul, inv_mul_cancel₀ ht] using hx)

def Along (direction : Point F) (x y : Point F) : Prop :=
  ∃ c : F, x - y = c • direction

theorem place_along_iff (d e p q z direction x y : Point F) (t : F) (ht : t ≠ 0) :
    Along direction (place d e p q z t x) (place d e p q z t y) ↔
      Along direction x y := by
  unfold Along
  rw [place_sub d e p q z t x y]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨t⁻¹ * c, ?_⟩
    have h := congrArg (fun v : Point F => t⁻¹ • v) hc
    simpa [smul_smul, inv_mul_cancel₀ ht] using h
  · rintro ⟨c, hc⟩
    exact ⟨t * c, by rw [hc, smul_smul]⟩

/-- Every affine parameter along a child segment is unchanged. -/
theorem place_affine_parameter (d e p q z x y : Point F) (t s : F) :
    place d e p q z t (x + s • (y - x)) =
      place d e p q z t x + s • (place d e p q z t y - place d e p q z t x) := by
  rw [add_comm (place d e p q z t x)]
  apply sub_eq_iff_eq_add.mp
  rw [place_sub d e p q z t, add_sub_cancel_left, place_sub d e p q z t y x,
    smul_smul, smul_smul, mul_comm t s]

theorem place_zero (d e p q z x : Point F) : place d e p q z 0 x = z := by
  simp [place]

end DegreeFourSlopes.TwoPort

#print axioms DegreeFourSlopes.TwoPort.terminal_difference
#print axioms DegreeFourSlopes.TwoPort.place_p
#print axioms DegreeFourSlopes.TwoPort.place_q
#print axioms DegreeFourSlopes.TwoPort.place_injective
#print axioms DegreeFourSlopes.TwoPort.place_along_iff
#print axioms DegreeFourSlopes.TwoPort.place_affine_parameter
