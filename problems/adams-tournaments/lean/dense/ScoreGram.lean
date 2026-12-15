import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The three-level inequality in score-gaps.tex. The first lemma expands
the rational Gram certificate as three squares and 55 nonnegative terms.
The final theorem constructs convex coordinates from the six input masses.
All polynomial identities are checked by Lean.
-/

namespace Adam.Score
noncomputable section

def objective (x y z q w t : ℝ) : ℝ :=
  let p := t-x-q
  let s := t-y
  let u := 1-2*t-z-w
  let a := x+y+z
  let b := q+w
  let base := 2*((x+q)*p-2*x*q+y*s) + (x+q+y)*u +
    (z+w)*(p+s)-2*(x*w+z*q)+2*y*w
  let adj := base - 2/5*((y+z)*s+y*u-a*((1-a)/2-b))
  149/100*adj + (2*t+a+b-(a-b)^2)/16

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem on_hull (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℝ)
    (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃) (h₄ : 0 ≤ a₄)
    (h₅ : 0 ≤ a₅) (h₆ : 0 ≤ a₆) (h₇ : 0 ≤ a₇) (h₈ : 0 ≤ a₈) (h₉ : 0 ≤ a₉)
    (hs : a₀+a₁+a₂+a₃+a₄+a₅+a₆+a₇+a₈+a₉ = 1) :
    objective ((a₂+a₃)/2) ((a₁+a₃+a₅)/2) (a₇+a₉/2) ((a₄+a₅)/2)
      ((a₈+a₉)/2) ((a₀+a₁+a₂+a₃+a₄+a₅)/2) ≤ 497/1000 := by
  let R := 8*((301)*a₀ + (116)*a₁ + (-110)*a₂ + (-313)*a₃ + (-130)*a₄ + (-277)*a₅ + (235)*a₆ + (-160)*a₇ + (49)*a₈ + (-271)*a₉)^2 +
        8*((-57)*a₀ + (259)*a₁ + (-240)*a₂ + (92)*a₃ + (-158)*a₄ + (150)*a₅ + (-148)*a₆ + (-5)*a₇ + (-300)*a₈ + (-218)*a₉)^2 +
        8*((121)*a₀ + (-73)*a₁ + (99)*a₂ + (-44)*a₃ + (208)*a₄ + (47)*a₅ + (-199)*a₆ + (-252)*a₇ + (-107)*a₈ + (-77)*a₉)^2 +
        1072*a₀*a₀ +
        4380*a₀*a₁ +
        6716*a₀*a₂ +
        11496*a₀*a₃ +
        264796*a₀*a₄ +
        12840*a₀*a₅ +
        981528*a₀*a₆ +
        11872*a₀*a₇ +
        8068*a₀*a₈ +
        13392*a₀*a₉ +
        1822*a₁*a₁ +
        9852*a₁*a₂ +
        35788*a₁*a₃ +
        7476*a₁*a₄ +
        7908*a₁*a₅ +
        553220*a₁*a₆ +
        35844*a₁*a₇ +
        20780*a₁*a₈ +
        11932*a₁*a₉ +
        52742*a₂*a₂ +
        57596*a₂*a₃ +
        3365508*a₂*a₄ +
        3352532*a₂*a₅ +
        172996*a₂*a₆ +
        706868*a₂*a₇ +
        779228*a₂*a₈ +
        781388*a₂*a₉ +
        2048*a₃*a₃ +
        2941468*a₃*a₄ +
        3191072*a₃*a₅ +
        12640*a₃*a₆ +
        891672*a₃*a₇ +
        970164*a₃*a₈ +
        820520*a₃*a₉ +
        156726*a₄*a₄ +
        5124*a₄*a₅ +
        1087428*a₄*a₆ +
        4129716*a₄*a₇ +
        10116*a₄*a₈ +
        1114972*a₄*a₉ +
        81496*a₅*a₅ +
        602368*a₅*a₆ +
        4383384*a₅*a₇ +
        11132*a₅*a₈ +
        1291032*a₅*a₉ +
        60160*a₆*a₆ +
        1054392*a₆*a₇ +
        690172*a₆*a₈ +
        1822568*a₆*a₉ +
        280968*a₇*a₇ +
        1345516*a₇*a₈ +
        1014336*a₇*a₉ +
        131950*a₈*a₈ +
        834740*a₈*a₉ +
        2848*a₉*a₉
  have hn : 0 ≤ R := by unfold R; positivity
  let W := a₀+a₁+a₂+a₃+a₄+a₅+a₆+a₇+a₈+a₉
  let x := (a₂+a₃)/2
  let y := (a₁+a₃+a₅)/2
  let z := a₇+a₉/2
  let q := (a₄+a₅)/2
  let w := (a₈+a₉)/2
  let t := (a₀+a₁+a₂+a₃+a₄+a₅)/2
  let D := fun r : ℝ =>
    149/100*(2*((x+q)*(t-x-q)-2*x*q+y*(t-y)) + (x+q+y)*(r-2*t-z-w) +
    (z+w)*(t-x-q+(t-y))-2*(x*w+z*q)+2*y*w -
    2/5*((y+z)*(t-y)+y*(r-2*t-z-w)-(x+y+z)*((r-(x+y+z))/2-(q+w)))) +
    (r*(2*t+(x+y+z)+(q+w))-(x+y+z-(q+w))^2)/16
  have he : 2000000*(497/1000 * W^2-D W) = R := by
    dsimp [D, x, y, z, q, w, t, W, R]
    ring
  rw [show W = 1 from hs] at he
  have hD : D 1 ≤ 497/1000 := by linarith only [he, hn]
  change objective x y z q w t ≤ 497/1000
  have heq : objective x y z q w t = D 1 := by
    dsimp [objective, D]
    ring
  exact heq.le.trans hD

theorem three_levels (x y z q w t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hp : x+q ≤ t) (hs : y ≤ t) (hu : z+w ≤ 1-2*t) (ht : t+w ≤ 1/2) :
    objective x y z q w t ≤ 497/1000 := by
  let p := t-x-q
  let b := min y p
  let c := min (y-b) x
  let d := y-b-c
  let e := min z w
  have hb₀ : 0 ≤ b := le_min hy (by dsimp [p]; linarith)
  have hb₁ : b ≤ p := min_le_right _ _
  have hb₂ : b ≤ y := min_le_left _ _
  have hc₀ : 0 ≤ c := le_min (by linarith) hx
  have hc₁ : c ≤ x := min_le_right _ _
  have hc₂ : c ≤ y-b := min_le_left _ _
  have hd₀ : 0 ≤ d := by dsimp [d]; linarith
  have hd₁ : d ≤ q := by
    dsimp [d, c, b, p]
    rw [min_def]
    split <;> rw [min_def] <;> split <;> linarith
  have he₀ : 0 ≤ e := le_min hz hw
  have he₁ : e ≤ z := min_le_left _ _
  have he₂ : e ≤ w := min_le_right _ _
  have hu' : 0 ≤ 1-2*t-z-2*w+e := by
    dsimp [e]
    rw [min_def]
    split <;> linarith
  have h := on_hull (2*(p-b)) (2*b) (2*(x-c)) (2*c) (2*(q-d)) (2*d)
    (1-2*t-z-2*w+e) (z-e) (2*(w-e)) (2*e)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hu' (by linarith) (by linarith) (by linarith)
    (by dsimp [p]; ring)
  have eq₁ : (2*(x-c)+2*c)/2 = x := by ring
  have eq₂ : (2*b+2*c+2*d)/2 = y := by dsimp [d]; ring
  have eq₃ : z-e+2*e/2 = z := by ring
  have eq₄ : (2*(q-d)+2*d)/2 = q := by ring
  have eq₅ : (2*(w-e)+2*e)/2 = w := by ring
  have eq₆ : (2*(p-b)+2*b+2*(x-c)+2*c+2*(q-d)+2*d)/2 = t := by
    dsimp [p]
    ring
  rw [eq₁, eq₂, eq₃, eq₄, eq₅, eq₆] at h
  exact h
end
end Adam.Score
