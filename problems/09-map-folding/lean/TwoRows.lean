import ExactVisits
import ConsecutiveRanks

/-!
# Two and three rows in the same model

Start here. A word is an array of Booleans, one per internal unit crease
in row-major order, east before south, false for mountain. At either
height 'atHeight' rejects all other lengths. See HeightLanguage and
RowExtension for the specification and MachineCompleteness for P and NP.

We finish the interval method developed in Nazeeh Abdul-Hadi's
Open Mathematics project. MIT credits the earlier polynomial algorithm
to Erik D. Demaine, Eric Liu and Tom Morgan. The argument uses Demaine's
later repair, particularly the two minima and parity of visits.
The proof constructs neither a sequence of physical motions nor an
equivalence of individual entries with a different strip search.

The executable chart is verified directly. Its measured form charges
every scheduled candidate. The translation of that count to word-RAM time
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

/-- State the question without using the width decoder. The ranks must
form a permutation of 0,...,h*n-1, as in the paper. -/
def paperLanguage (h : Nat) (w : Word) : Prop :=
  0<h ∧ ∃ n, 0<n ∧ w.size=(2*h-1)*n-h ∧
    ∃ r, PermutationStack (sheetAt h n (labels w)) r

/-- The exact length determines the width. Closing gaps in the ranks
does not affect either direction or interleaving on any side. -/
theorem physical_input (h : Nat) : paperLanguage h=atHeight h := by
  funext w
  apply propext
  unfold paperLanguage atHeight
  dsimp only
  constructor
  · rintro ⟨p,n,q,l,t⟩
    have a : h≤(2*h-1)*n := by
      have b := Nat.mul_le_mul_left (2*h-1) (show 1≤n from q)
      rw [Nat.mul_one] at b
      omega
    have d : (w.size+h)/(2*h-1)=n := by
      rw [l,Nat.sub_add_cancel a,Nat.mul_div_cancel_left _ (by omega)]
    rw [d]
    exact ⟨p,q,l,(permutation_iff _).mpr t⟩
  rintro ⟨p,q,l,t⟩
  exact ⟨p,_,q,l,(permutation_iff _).mp t⟩

theorem finite_decision (w : Word) :
    Chart.accepts w=true ↔ paperLanguage 2 w := by
  rw [physical_input];exact (recognition w).1

theorem finite_classification :
    Deterministic (paperLanguage 2) ∧ NPComplete (paperLanguage 3) ∧
      (Deterministic (paperLanguage 3) ↔ ∀ L, Deterministic L ↔ Nondeterministic L) := by
  rw [physical_input,physical_input];exact classification

#print axioms physical_input
#print axioms finite_decision
#print axioms finite_classification
#print axioms recognition
#print axioms work
#print axioms schedule
#print axioms classification

end TwoRows
