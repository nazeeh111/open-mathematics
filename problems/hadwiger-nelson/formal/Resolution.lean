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

section AlgebraicTests
noncomputable section
open OAI.PlaneFiveColor.Spectral
open Finset
open scoped Classical

/-- On a specified finite set, every assignment of six labels has a bad pair. -/
def Obstructs (V : Finset E) : Prop :=
  ∀ c : (↥V) → Fin 6, ∃ x y : (↥V), ‖(x.val:ℂ)-(y.val:ℂ)‖ = 1 ∧ c x=c y

/-- The algebraic obstruction uses the same transfer as the full-plane theorem. -/
theorem algebraic_of_no_law (h : ¬ Cover.HasLaw) :
    ∃ V : Finset E, Obstructs V := by
  apply finite_witness (fun x y : E => ‖(x:ℂ)-(y:ℂ)‖=1) (by decide : 0<6)
  intro c
  by_contra! contra
  exact h (Transfer.law_from_labels ⟨c,contra⟩)

/-- A complete joint law on a finite set induces this agreement probability
at every unit pair. There is no assumption about the other distances. -/
def UnitMarginal (V : Finset E) (p : ℝ) (w : (↥V → Fin 6) → ℝ) : Prop :=
  (∀ c, 0 ≤ w c) ∧ (∑ c, w c)=1 ∧
    ∀ x y : (↥V), ‖(x.val:ℂ)-(y.val:ℂ)‖=1 →
      (∑ c, if c x=c y then w c else 0)=p

/-- Count each undirected unit edge once, using an arbitrary ordering. -/
def testEdges (V : Finset E) (index : ↥V ≃ Fin (Fintype.card ↥V)) : Finset (↥V × ↥V) :=
  univ.filter fun z => index z.1 < index z.2 ∧ ‖(z.1.val:ℂ)-(z.2.val:ℂ)‖=1

theorem marginal_bound (V : Finset E) (obs : Obstructs V)
    (index : ↥V ≃ Fin (Fintype.card ↥V)) (p : ℝ) (w : (↥V → Fin 6) → ℝ)
    (law : UnitMarginal V p w) : 1 ≤ (testEdges V index).card * p := by
  let F := testEdges V index
  let val := fun (c : ↥V → Fin 6) (e : ↥V × ↥V) =>
    if c e.1=c e.2 then w c else (0:ℝ)
  obtain ⟨pos,tot,each⟩ := law
  have per (c : ↥V → Fin 6) : w c ≤ ∑ e ∈ F, val c e := by
    obtain ⟨x,y,hxy,he⟩ := obs c
    have ne : index x ≠ index y := by
      intro h
      have e := index.injective h
      rw [e] at hxy
      simp at hxy
    have found : ∃ e ∈ F, c e.1=c e.2 := by
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,lt,hxy⟩,he⟩
      · exact ⟨(y,x),mem_filter.mpr ⟨mem_univ _,lt,(norm_sub_rev _ _).trans hxy⟩,he.symm⟩
    obtain ⟨e,hem,eq⟩ := found
    have b := single_le_sum (f:=val c) (s:=F)
      (fun d _ => by dsimp only [val]; split <;> [exact pos c; exact le_rfl]) hem
    rwa [show val c e = w c from by simp only [val, eq, if_true]] at b
  calc
    1 = ∑ c, w c := tot.symm
    _ ≤ ∑ c, ∑ e ∈ F, val c e := sum_le_sum (fun c _ => per c)
    _ = ∑ e ∈ F, ∑ c, val c e := sum_comm
    _ = ∑ _e ∈ F, p := sum_congr rfl fun e he => each e.1 e.2 (mem_filter.mp he).2.2
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- A single finite test excludes every zero-agreement law on algebraic points. -/
theorem finite_marginal_test :
    ∃ V : Finset E, Obstructs V ∧
      ∀ (index : ↥V ≃ Fin (Fintype.card ↥V)) (p : ℝ) (w : (↥V → Fin 6) → ℝ),
        UnitMarginal V p w → 1 ≤ (testEdges V index).card * p := by
  obtain ⟨V,hV⟩ := algebraic_of_no_law Cover.not_hasLaw
  exact ⟨V,hV,marginal_bound V hV⟩

end
end AlgebraicTests

#print axioms PlaneSix.six_fails
#print axioms PlaneSix.seven_works
#print axioms PlaneSix.exact_chromatic_number
#print axioms PlaneSix.finite_seven
#print axioms PlaneSix.finite_marginal_test
#print axioms Erdos508.HadwigerNelsonProblem
end PlaneSix
