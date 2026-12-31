import ExactVisits

/-!
# Two and three rows in the same model

Start here. A word is an array of Booleans, one per internal unit crease
in row-major order, east before south, false for mountain. At either
height 'atHeight' rejects all other lengths. See HeightLanguage and
RowExtension for the specification and MachineCompleteness for P and NP.

The interval method is due to Nazeeh Abdul-Hadi. It builds on the ray
approach of Erik D. Demaine and Tom Morgan and on Demaine's repair of
the stack argument, particularly the two minima and parity of visits.
The proof constructs neither a sequence of physical motions nor an
equivalence of individual entries with a different strip search.

The executable chart is verified directly. Its measured form counts
visits to bounded loops. The translation of that count to word-RAM time
is in the paper. Independently, 'Deterministic' is a statement about
actual one-tape machine steps, not the cost of evaluating Lean code.
-/
namespace TwoRows
open Morgan ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau ThreeRows.Rectangles

/-- The binary decision, the mathematical cut rule and the machine
language all agree with unrestricted physical stack existence. -/
theorem recognition (w : Word) :
    (Chart.accepts w=true ↔ atHeight 2 w) ∧
    (Packed.intervalTest w ↔ atHeight 2 w) ∧
    (Morgan.Boundary.marked w ↔ atHeight 2 w) :=
  ⟨Chart.accepts_iff w,Packed.interval_correct w,Packed.recognizes_two w⟩

/-- m = 2n is the perimeter length. The rectangular table has m rows
of 2m+1 addresses. Each stores six Boolean values. -/
theorem work (w : Word) :
    let m := 2*Packed.columns w
    let b := Chart.table (Chart.letters w) (2*m) m
    (Chart.Work.decision w).value=Chart.accepts w ∧
    (Chart.Work.decision w).visits≤20*(m+1)^3 ∧
    b.size=m ∧ ∀ i, ∀ h : i<b.size, b[i].size=2*m+1 := by
  obtain ⟨a,_,c⟩ := Chart.Work.scheduled_decision w
  exact ⟨a,c,Chart.Work.chart_shape _ _ _ _⟩

/-- Charge every candidate index, even when a success would permit
an early exit. A failure of the initial test needs only the input scan. -/
theorem schedule (w : Word) :
    let n := Packed.columns w
    let m := 2*n
    (Chart.Work.decision w).visits = if Chart.localTest w then
      4*m^3+3*m^2+n+1 else (n-1)+1 :=
  Chart.Work.exact_visits w

/-- The model and all encodings are shared. No hardness or separation
hypothesis is needed for the first two conclusions. -/
theorem classification :
    Deterministic (atHeight 2) ∧ NPComplete (atHeight 3) ∧
      (Deterministic (atHeight 3) ↔ ∀ L, Deterministic L ↔ Nondeterministic L) :=
  Packed.two_three_classification

#print axioms recognition
#print axioms work
#print axioms schedule
#print axioms classification

end TwoRows
