import OAI.Geometry.PlaneColoring.Erdos508
import OAI.Geometry.PlaneColoring.StationaryLawObstruction
import OAI.Geometry.PlaneColoring.Transfer.StationaryLabelField
import FiniteWitness

/-!
The lower and upper bounds are due to OpenAI, family 158, December 2026.
This file specializes the upstream proofs, spelling out the quantifiers and
applying a separate compactness proof to the unrestricted lower bound.
Use the matching upstream toolchain and the replay instructions in README.md.
-/
namespace PlaneSix
open OAI.Problem160 OAI.Geometry.PlaneColoring

/-- Every labelling has a monochromatic pair, including arbitrary label classes. -/
theorem six_fails (c : EuclideanSpace ℝ (Fin 2) → Fin 6) :
    ∃ x y, dist x y = 1 ∧ c x = c y := by
  by_contra h
  have p : ProperColoring 6 :=
    ⟨c, fun x y edge same => h ⟨x, y, edge, same⟩⟩
  exact Cover.not_hasLaw (Transfer.hasLaw_of_properColoring p)

/-- A total Borel seven-colouring, so in particular all boundaries are assigned. -/
theorem seven_works :
    ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 7, Measurable c ∧
      ∀ x y, dist x y = 1 → c x ≠ c y :=
  OAI.Problem160.exists_measurable_proper_seven

theorem exact_chromatic_number :
    (SimpleGraph.fromRel (fun x y : EuclideanSpace ℝ (Fin 2) =>
       dist x y = 1)).chromaticNumber = 7 :=
  OAI.Geometry.PlaneColoring.chromaticNumber_unitDistanceGraph

/-- Existence of a finite induced graph with given coordinates in the real plane.
This assertion does not provide a numerical upper bound on its size. -/
theorem finite_seven :
    ∃ V : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ c : (↥V) → Fin 6, ∃ x y : (↥V), dist x.val y.val = 1 ∧ c x = c y) ∧
      (∃ c : (↥V) → Fin 7, ∀ x y : (↥V), dist x.val y.val = 1 → c x ≠ c y) := by
  obtain ⟨V,hV⟩ := finite_witness (fun x y : EuclideanSpace ℝ (Fin 2) => dist x y = 1)
    (by decide : 0 < 6) six_fails
  obtain ⟨c,_,hc⟩ := seven_works
  exact ⟨V,hV,fun x => c x.val,fun x y => hc x.val y.val⟩

#print axioms PlaneSix.six_fails
#print axioms PlaneSix.seven_works
#print axioms PlaneSix.exact_chromatic_number
#print axioms PlaneSix.finite_seven
#print axioms Erdos508.HadwigerNelsonProblem
end PlaneSix
