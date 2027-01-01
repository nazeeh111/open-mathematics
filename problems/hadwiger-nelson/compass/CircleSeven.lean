import CircleTransfer
import OAI.Geometry.PlaneColoring.StationaryLawObstruction

namespace PlaneSix.UnitCompass

/-- Starting at two opposite corners of a unit square and repeatedly
adjoining intersections of unit circles, every sufficiently late round
has chromatic number exactly seven. -/
theorem eventually_seven : ∃ n, ∀ m ≥ n, (roundGraph m).chromaticNumber = 7 :=
  FromCircles.from_no_law OAI.Geometry.PlaneColoring.Cover.not_hasLaw

#print axioms eventually_seven
end PlaneSix.UnitCompass
