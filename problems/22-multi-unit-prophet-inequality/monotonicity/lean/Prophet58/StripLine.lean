import Prophet58.PairLine
import Prophet58.Tree

/-! Support lines and convexity for a piecewise linear interpolant. -/
namespace Prophet58.Strip
noncomputable section
open Pair

def diff (v : ℕ → ℝ) (i : ℕ) := v (i+1)-v i

def convex (v : ℕ → ℝ) := Monotone (diff v)

def frac (x : ℝ) := x-⌊x⌋₊

variable {v w : ℕ → ℝ} {x y p : ℝ}

theorem frac_nn (hx : 0 ≤ x) : 0 ≤ frac x := sub_nonneg.mpr (Nat.floor_le hx)
theorem frac_le (x : ℝ) : frac x ≤ 1 := by unfold frac;linarith only [Nat.lt_floor_add_one x]

theorem knot (v : ℕ → ℝ) (x : ℝ) :
    interp v x = mix (frac x) (v (⌊x⌋₊+1)) (v ⌊x⌋₊) := by
  simp only [interp,frac,mix]
  ring

theorem coordinate (x : ℝ) :
    mix (frac x) ((⌊x⌋₊:ℝ)+1) (⌊x⌋₊:ℝ) = x := by
  unfold mix frac
  ring

theorem weighted (p : ℝ) (v w : ℕ → ℝ) (x : ℝ) :
    interp (fun i => mix p (v i) (w i)) x = mix p (interp v x) (interp w x) := by
  simp only [interp,mix]
  ring

theorem blend_convex (hv : convex v) (hw : convex w) (hp : 0 ≤ p) (hu : p ≤ 1) :
    convex (fun i => mix p (v i) (w i)) := by
  intro i j h
  have m := mix_mono hp hu (hv h) (hw h)
  simp only [diff,mix] at m ⊢
  linarith only [m]

theorem support_nat (hv : convex v) (i j : ℕ) :
    v i + ((j:ℝ)-i)*diff v i ≤ v j := by
  rcases le_total i j with h|h
  · induction j,h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have d := hv hj
      rw [Nat.cast_succ]
      unfold diff at *
      linarith only [ih,d]
  have a : Antitone (fun r : ℕ => v (min r i) - (↑(min r i):ℝ)*diff v i) := by
    apply antitone_nat_of_succ_le
    intro r
    rcases lt_or_ge r i with u|u
    · rw [min_eq_left (show r+1 ≤ i from u),min_eq_left u.le,Nat.cast_succ]
      have b := hv u.le
      unfold diff at *
      linarith only [b]
    rw [min_eq_right (by omega : i ≤ r+1),min_eq_right u]
  have g := a h
  simp only [min_self,min_eq_left h] at g
  linarith only [g]

theorem support (hv : convex v) (i : ℕ) (hx : 0 ≤ x) :
    v i + (x-i)*diff v i ≤ interp v x := by
  have a := mix_mono (frac_nn hx) (frac_le x)
    (support_nat hv i (⌊x⌋₊+1)) (support_nat hv i ⌊x⌋₊)
  rw [knot]
  rw [Nat.cast_succ] at a
  unfold mix frac at *
  linarith only [a]

theorem through (hv : convex v) (x : ℝ) (hy : 0 ≤ y) :
    interp v x + (y-x)*diff v ⌊x⌋₊ ≤ interp v y := by
  refine le_trans (le_of_eq ?_) (support hv ⌊x⌋₊ hy)
  unfold diff
  simp only [interp]
  ring

theorem chord (hv : convex v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hu : p ≤ 1) :
    interp v (mix p x y) ≤ mix p (interp v x) (interp v y) := by
  have a := mix_mono hp hu (through hv (mix p x y) hx) (through hv (mix p x y) hy)
  refine le_trans (le_of_eq ?_) a
  unfold mix
  ring

theorem interp_at (v : ℕ → ℝ) (i : ℕ) : interp v i = v i := by
  simp [interp]

theorem interp_shift (v : ℕ → ℝ) (i : ℕ) (hx : 0 ≤ x) :
    interp v ((i:ℝ)+x) =
      v (i+⌊x⌋₊)+frac x * (v (i+⌊x⌋₊+1)-v (i+⌊x⌋₊)) := by
  have e : ⌊(i:ℝ)+x⌋₊ = i+⌊x⌋₊ := by rw [add_comm,Nat.floor_add_natCast hx,add_comm]
  simp only [interp,frac,e,Nat.cast_add]
  ring

end
end Prophet58.Strip
