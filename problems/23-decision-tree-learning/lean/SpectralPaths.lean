import Lean

namespace SpectralPaths

/-- A frequency mask represented by its indicator. Toggling a route
coordinate leaves all bits in the separate payload pool unchanged. -/
theorem toggleProjection {α : Type} [DecidableEq α]
    (pool mask : α → Bool) (i : α) (route : pool i = false) :
    (fun a => pool a && (if a = i then !(mask a) else mask a)) =
      (fun a => pool a && mask a) := by
  funext a
  by_cases eq : a = i
  · subst a
    simp [route]
  · simp [eq]

end SpectralPaths

namespace SpectralPaths

private theorem sumNeg (z : List Int) : (z.map (fun x => -x)).sum = -z.sum := by
  induction z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem permIntSum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- Fourier cancellation on a raw-address slice: an input permutation
preserves the list and changes the sign of the Fourier summand. -/
theorem pairedSliceZero {α : Type} (sample : List α) (move : α → α)
    (term : α → Int) (preserves : (sample.map move).Perm sample)
    (reverses : ∀ x, term (move x) = -term x) : (sample.map term).sum = 0 := by
  have h := permIntSum (preserves.map term)
  have point : (term ∘ move) = (fun x => -term x) := by
    funext x
    exact reverses x
  rw [List.map_map, point] at h
  have neg := sumNeg (sample.map term)
  simp only [List.map_map, Function.comp_def] at neg
  omega

end SpectralPaths
