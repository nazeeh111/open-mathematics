import RollingDieCycle.Model.Edges

/-! A check on the meaning of the closing move, using the public die and board. -/
namespace Topp68
open DiceSwitch DiceReduction

def small : Board where
  height := 2
  width := 3
  digits := [5,1,5, 3,1,4]
  width_pos := by decide
  height_pos := by decide
  size_eq := by decide
  valid := by decide

/-- The last roll returns to the same square and displays the required digit.
There need not be a single pose shared by the two ends of the walk. -/
def weakTour (b : Board) (vs : List Visit) : Prop :=
  Route b vs ∧ 3 ≤ vs.length ∧
  ∃ first last finish : Visit, vs.head? = some first ∧ vs.getLast? = some last ∧
    LegalMove last finish ∧ finish.square = first.square ∧
    (pose finish.orientation).top = b.label first.square

/-- Starts at the top middle. The six rolls, counting the return, are ESWWNE. -/
def exampleVisits : List Visit :=
  [⟨(0,1),0⟩, ⟨(0,2),4⟩, ⟨(1,2),17⟩, ⟨(1,1),1⟩, ⟨(1,0),21⟩, ⟨(0,0),6⟩]

theorem weak_yes : weakTour small exampleVisits := by
  refine ⟨(verify_spec _ _).mp (by decide), by decide,
    ⟨(0,1),0⟩, ⟨(0,0),6⟩, ⟨(0,1),2⟩, ?_⟩
  decide

example : pose 0 = ⟨1,2,3⟩ ∧ pose 2 = ⟨1,5,4⟩ := by decide

/-- From a fixed pose at the top middle at most one neighbor is usable.
South repeats 1. East and west cannot both display 5. -/
private theorem only_neighbor {a b : Visit}
    (atMiddle : a.square = (0,1))
    (here : (pose a.orientation).top = 1)
    (there : (pose b.orientation).top = small.label b.square)
    (edge : LegalMove a b) :
    b.square = if (pose a.orientation).eastFace = 5 then (0,0) else (0,2) := by
  obtain ⟨d, h⟩ : ∃ d, StepIn d a b := by
    rcases edge with hn | he | hs | hw
    · exact ⟨_, hn⟩
    · exact ⟨_, he⟩
    · exact ⟨_, hs⟩
    · exact ⟨_, hw⟩
  obtain ⟨xy, roll⟩ := h
  rw [atMiddle] at xy
  rw [← roll] at there
  cases d with
  | north => simp [RollDir.adjacent] at xy
  | west =>
    change 0 = b.square.1 ∧ 1 = b.square.2 + 1 at xy
    have e : b.square = (0,0) := Prod.ext xy.1.symm (Nat.succ.inj xy.2.symm)
    rw [e] at there ⊢
    change (pose a.orientation).eastFace = 5 at there
    simp [there]
  | east =>
    have e : b.square = (0,2) := Prod.ext xy.1.symm xy.2.symm
    rw [e] at there ⊢
    change 7 - (pose a.orientation).eastFace = 5 at there
    rw [if_neg (by omega)]
  | south =>
    have e : b.square = (1,1) := Prod.ext xy.1.symm xy.2.symm
    rw [e] at there
    have no : ∀ i : Fin 24, (pose i).top = 1 → (south (pose i)).top ≠ 1 := by decide
    exact (no _ here there).elim

/-- Excludes every full-pose cycle, including other starts and orders. -/
theorem full_no : ¬ CycleSolvable small := by
  rintro ⟨vs,r⟩
  have inside : small.inside (0,1) := by constructor <;> decide
  obtain ⟨i, hi⟩ := r.toRoute.locate inside
  obtain ⟨j,k,hjk,hij,hik⟩ := CycleNeighborTime.two_neighbors r.at_least_three i
  have lab (u : Fin vs.length) := r.labels vs[u.val] (List.getElem_mem _)
  have here := lab i
  rw [hi] at here
  have e₁ := only_neighbor hi here (lab j) (r.step_neighbor hij)
  have e₂ := only_neighbor hi here (lab k) (r.step_neighbor hik)
  exact hjk (r.toRoute.unique_index j k (e₁.trans e₂.symm))

theorem separation : (∃ vs, weakTour small vs) ∧ ¬ CycleSolvable small :=
  ⟨⟨_, weak_yes⟩, full_no⟩

#print axioms Topp68.separation
end Topp68
