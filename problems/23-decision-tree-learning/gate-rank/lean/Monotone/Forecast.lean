import Monotone.Lookahead

/-! A sharp stopping identity in a finite fair stream. Maximize
the value of stopping by dynamic programming. A prescribed level
maximizes even over all adaptive stopping rules if the reward has
the two indicated one-step properties, in the indicated order. -/
namespace CubeTree.Forecast
open Lookahead

variable {X : Type}

def step (l r : X → X) (v : X → ℚ) (x : X) := mid (v (l x)) (v (r x))

def fixed (l r : X → X) (v : X → ℚ) : ℕ → X → ℚ
| 0 => v
| n+1 => step l r (fixed l r v n)

def best (l r : X → X) (v : X → ℚ) : ℕ → X → ℚ
| 0 => v
| n+1 => fun x => max (v x) (step l r (best l r v n) x)

theorem step_le (l r : X → X) {v w : X → ℚ}
    (x : X) (hl : v (l x) ≤ w (l x)) (hr : v (r x) ≤ w (r x)) :
    step l r v x ≤ step l r w x := by
  unfold step mid
  linarith only [hl, hr]

theorem canStop (l r : X → X) (v : X → ℚ) (x : X) (n : ℕ) :
    v x ≤ best l r v n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

variable (l r : X → X) (v : X → ℚ) (rem : X → ℕ)
  (nextL : ∀ x, 0 < rem x → rem (l x) + 1 = rem x)
  (nextR : ∀ x, 0 < rem x → rem (r x) + 1 = rem x)
  (h : ℕ)
  (early : ∀ x, h < rem x → v x ≤ step l r v x)
  (late : ∀ x, 0 < rem x → rem x ≤ h → step l r v x ≤ v x)

include nextL nextR late in
theorem pastPeak (n : ℕ) (x : X) (size : rem x = n) (le : n ≤ h) :
    best l r v n x = v x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have pos : 0 < rem x := by omega
    have hl := ih (l x) (by have := nextL x pos; omega) (by omega)
    have hr := ih (r x) (by have := nextR x pos; omega) (by omega)
    rw [best]
    apply max_eq_left
    have bound := late x pos (by omega)
    unfold step at *
    rwa [hl, hr]

include nextL nextR early late in
theorem peak (k : ℕ) (x : X) (size : rem x = h+k) :
    best l r v (h+k) x = fixed l r v k x := by
  induction k generalizing x with
  | zero =>
    simpa only [Nat.add_zero, fixed] using
      pastPeak l r v rem nextL nextR h late h x (by omega) le_rfl
  | succ k ih =>
    have pos : 0 < rem x := by omega
    have hl := ih (l x) (by have := nextL x pos; omega)
    have hr := ih (r x) (by have := nextR x pos; omega)
    have hstep : v x ≤ step l r (best l r v (h+k)) x :=
      (early x (by omega)).trans (step_le l r x
        (canStop l r v (l x) _) (canStop l r v (r x) _))
    rw [Nat.add_succ, best]
    change max (v x) (step l r (best l r v (h+k)) x) = _
    rw [max_eq_right hstep, fixed]
    unfold step
    rw [hl, hr]

/-- For a binary conditional probability with fair mean the
expected unresolved variance cannot increase. -/
theorem variance (a b : ℚ) :
    mid (a*(1-a)) (b*(1-b)) ≤ mid a b * (1-mid a b) := by
  unfold mid
  linarith only [sq_nonneg (a-b)]

/-- On a symmetric stream the conditional variance of the mean after
a fixed horizon equals the quadratic gain of an experiment of that length. -/
theorem horizon (l r : X → X) (p : X → ℚ) (j : ℕ) (x : X)
    (mart : fixed l r p j x = p x) :
    fixed l r (fun y => (p y - p x)^2) j x =
      fixed l r (fun y => (p y)^2) j x - (p x)^2 := by
  have identity (n : ℕ) (z : X) :
      fixed l r (fun y => (p y - p x)^2) n z =
        fixed l r (fun y => (p y)^2) n z -
        2*p x*fixed l r p n z + (p x)^2 := by
    induction n generalizing z with
    | zero =>
      simp only [fixed]
      ring
    | succ n ih =>
      simp only [fixed, step, ih, mid]
      ring
  rw [identity, mart]
  ring

end CubeTree.Forecast
