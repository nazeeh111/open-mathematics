import ThreeStarAligned
import ThreeStarSharp
import ThreeStarTwo
import ThreeStarReflex
namespace ThreeStarCensus
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row {typ : Nat} {l : Rows}
    (h : l ∈ census (points typ)) (v : verified typ (census (points typ))) :
    test typ l := List.all_eq_true.mp v l h

theorem alignedObstruction {L} (h : L ∈ census flat) :
    ¬ Pass (rule 3) last start (extra 3 L) := by
  have t := row (typ := 0) h alignedCheck.1
  simp [test] at t
  exact noPass t.2

theorem reflexObstruction {L} (h : L ∈ census reflex) :
    ¬ Pass (rule 3) last start (extra 3 L) := by
  have t := row (typ := 3) h reflexCheck.1
  simp [test] at t
  exact noPass t.2

theorem threeVisits {L} (h : L ∈ census sharp)
    (g : Pass (rule 3) last start (extra 3 L)) : 14 ≤ L.length := by
  have t := row (typ := 1) h sharpCheck.1
  simp [test] at t
  exact t.2.1.resolve_right (fun e => noPass e g)

theorem oneVisit {L} (h : L ∈ census sharp)
    (g : Pass (rule 1) last start (extra 1 L)) : 12 ≤ L.length := by
  have t := row (typ := 1) h sharpCheck.1
  simp [test] at t
  exact t.2.2.resolve_right (fun e => noPass e g)

theorem twoVisits {L} (h : L ∈ census twoSite)
    (g : Pass (rule 2) last start (extra 2 L)) : 13 ≤ L.length := by
  have t := row (typ := 2) h twoCheck.1
  simp [test] at t
  exact t.2.resolve_right (fun e => noPass e g)

#print axioms alignedObstruction
#print axioms reflexObstruction
#print axioms oneVisit
#print axioms twoVisits
#print axioms threeVisits
end ThreeStarCensus
