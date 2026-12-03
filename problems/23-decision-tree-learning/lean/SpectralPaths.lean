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
