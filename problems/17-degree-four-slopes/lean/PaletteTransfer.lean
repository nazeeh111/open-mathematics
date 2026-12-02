import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/PaletteTransfer.lean` in a project with the
pinned mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.PaletteTransfer

abbrev Point (F : Type) := F × F

variable {F : Type} [Field F]

def width (a b : Point F) : F := b.1 - a.1

def Horizontal (a b : Point F) : Prop :=
  b.2 = a.2

def Vertical (a b : Point F) : Prop :=
  b.1 = a.1

def Slope (t : F) (a b : Point F) : Prop :=
  b.2 - a.2 = t * (b.1 - a.1)

def Parallel (direction a b : Point F) : Prop :=
  direction.2 * (b.1 - a.1) = direction.1 * (b.2 - a.2)

/-- For the variable module, the input is A→B and the output is D→C.
The five prescribed directions force the output width to be t times
the input width, even if one or both are negative. -/
theorem variable_width (t : F) (a b c d : Point F)
    (hab : Horizontal a b) (hcd : Horizontal c d) (hbc : Vertical b c)
    (hac : Slope t a c) (hbd : Slope (-1) b d) :
    width d c = t * width a b := by
  unfold Horizontal at hab hcd
  unfold Vertical at hbc
  unfold Slope at hac hbd
  unfold width
  linear_combination -hbd + hac + hcd - hab + (1 + t) * hbc

/-- The comparator prescribes slope −1/phi on AC and uses the opposite
output orientation C→D. Its outgoing width is the input divided by phi. -/
theorem comparator_width (phi : F) (a b c d : Point F)
    (hab : Horizontal a b) (hcd : Horizontal c d) (hbc : Vertical b c)
    (hac : Slope (-1 / phi) a c) (hbd : Slope (-1) b d) :
    width c d = width a b / phi := by
  have h := variable_width (-1 / phi) a b c d hab hcd hbc hac hbd
  unfold width at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination -h

/-- The prescribed comparator slope also fixes the signed height of C
above the first horizontal bar. -/
theorem comparator_height (phi : F) (a b c : Point F)
    (hbc : Vertical b c) (hac : Slope (-1 / phi) a c) :
    c.2 - a.2 = -(width a b / phi) := by
  unfold Vertical at hbc
  unfold Slope at hac
  unfold width
  rw [hbc] at hac
  simp only [div_eq_mul_inv] at hac ⊢
  linear_combination hac

/-- Two connectors parallel to one nonhorizontal direction transmit signed
width from the horizontal bar A→B to the horizontal bar A'→B'. -/
theorem connector_width (u a b a' b' : Point F) (hu : u.2 ≠ 0)
    (hab : Horizontal a b) (hab' : Horizontal a' b')
    (haa' : Parallel u a a') (hbb' : Parallel u b b') :
    width a' b' = width a b := by
  unfold Horizontal at hab hab'
  unfold Parallel at haa' hbb'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left hu
  unfold width
  linear_combination hbb' - haa' + u.1 * hab' - u.1 * hab

/-- A chain of m variable modules connected by width-preserving links
multiplies the signed input width by t^m. -/
theorem chain_width (t : F) (w : Nat → F) (m : Nat)
    (hStep : ∀ k < m, w (k + 1) = t * w k) :
    w m = t ^ m * w 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hStep m (Nat.lt_succ_self m),
      ih (fun k hk => hStep k (Nat.lt_trans hk (Nat.lt_succ_self m))), pow_succ]
    ring

/-- Closing a chain through the comparator forces t^m=phi. The nonzero
input width is exactly what allows cancellation. -/
theorem closed_chain_forces_power (t phi : F) (w : Nat → F) (m : Nat)
    (hPhi : phi ≠ 0) (hInput : w 0 ≠ 0)
    (hStep : ∀ k < m, w (k + 1) = t * w k)
    (hClose : w 0 = w m / phi) :
    t ^ m = phi := by
  have h := (eq_div_iff hPhi).mp hClose
  rw [chain_width t w m hStep] at h
  apply mul_right_cancel₀ hInput
  linear_combination -h

end DegreeFourSlopes.PaletteTransfer

#print axioms DegreeFourSlopes.PaletteTransfer.variable_width
#print axioms DegreeFourSlopes.PaletteTransfer.comparator_width
#print axioms DegreeFourSlopes.PaletteTransfer.comparator_height
#print axioms DegreeFourSlopes.PaletteTransfer.connector_width
#print axioms DegreeFourSlopes.PaletteTransfer.closed_chain_forces_power
