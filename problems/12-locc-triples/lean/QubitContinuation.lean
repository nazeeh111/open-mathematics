import Std.Tactic

namespace LOCC.QubitContinuation

/-- A linear overlap that already vanishes on the identity vanishes on both
    spectral projections of a nonscalar two-eigenvalue effect. The scalar
    action on overlaps must be faithful for the nonzero spectral gap. -/
theorem spectral_projections_of_preserved_effect [Zero V] [Add V] [Sub V]
    [Add A] [Sub A] [OfNat A 1]
    (scale : S → A → A) (scaleValue : S → V → V) (overlap : A → V)
    (map_add : ∀ x y, overlap (x + y) = overlap x + overlap y)
    (map_sub : ∀ x y, overlap (x - y) = overlap x - overlap y)
    (map_scale : ∀ s x, overlap (scale s x) = scaleValue s (overlap x))
    (scale_zero : ∀ s, scaleValue s 0 = 0)
    (zero_add : ∀ v : V, 0 + v = v)
    (zero_sub_zero : (0 : V) - 0 = 0)
    (α β : S) (gap_cancel : ∀ v, scaleValue β v = 0 → v = 0)
    (p : A) (initial : overlap 1 = 0)
    (preserved : overlap (scale α 1 + scale β p) = 0) :
    overlap p = 0 ∧ overlap (1 - p) = 0 := by
  have projected : overlap p = 0 := by
    apply gap_cancel
    simpa only [map_add, map_scale, initial, scale_zero, zero_add] using preserved
  exact ⟨projected, by rw [map_sub, initial, projected, zero_sub_zero]⟩

/-- A split preserving the overlap also preserves any linear combination of
    its two projections, including either outcome of the original POVM. -/
theorem preserved_effect_of_spectral_projections [Zero V] [Add V] [Sub A]
    [Add A] [OfNat A 1]
    (scale : S → A → A) (scaleValue : S → V → V) (overlap : A → V)
    (map_add : ∀ x y, overlap (x + y) = overlap x + overlap y)
    (map_scale : ∀ s x, overlap (scale s x) = scaleValue s (overlap x))
    (scale_zero : ∀ s, scaleValue s 0 = 0) (zero_add_zero : (0 : V) + 0 = 0)
    (p : A) (first : overlap p = 0) (second : overlap (1 - p) = 0)
    (weight_p weight_complement : S) :
    overlap (scale weight_p p + scale weight_complement (1 - p)) = 0 := by
  rw [map_add, map_scale, map_scale, first, second, scale_zero, scale_zero, zero_add_zero]

end LOCC.QubitContinuation
