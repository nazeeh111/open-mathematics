import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.FinRange

/-! Exact finite obstruction for the independent ternary edge tables. -/

namespace AME86.TernaryEdges

abbrev Word := Fin 3 × Fin 3 × Fin 3

/-- Coordinate differences, with residues represented by 0, 1 and 2. -/
def differences (u v : Word) : List Nat :=
  [(u.1.val + 3 - v.1.val) % 3,
   (u.2.1.val + 3 - v.2.1.val) % 3,
   (u.2.2.val + 3 - v.2.2.val) % 3]

def compatible (u v : Word) : Bool :=
  (differences u v).contains 1 && (differences u v).contains 2

private def words : List Word :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b =>
      (List.finRange 3).map fun c => (a, b, c)

private theorem mem_words (w : Word) : w ∈ words := by
  rcases w with ⟨a, b, c⟩
  simp [words]

/-- Exhaustively choose the next word and restrict later candidates
to those compatible with it. -/
private def search : Nat → List Word → Bool
  | 0, _ => true
  | n + 1, pool => pool.any fun head => search n (pool.filter (compatible head))

private theorem search_complete (chosen : List Word) (pool : List Word)
    (pairwise : chosen.Pairwise fun a b => compatible a b = true)
    (contained : ∀ w ∈ chosen, w ∈ pool) : search chosen.length pool = true := by
  induction chosen generalizing pool with
  | nil => rfl
  | cons head tail ih =>
    have ht := (List.pairwise_cons.mp pairwise).2
    have hc := (List.pairwise_cons.mp pairwise).1
    change pool.any (fun w => search tail.length (pool.filter (compatible w))) = true
    apply List.any_eq_true.mpr
    refine ⟨head, contained head (by simp), ih _ ht ?_⟩
    intro w hw
    exact List.mem_filter.mpr ⟨contained w (by simp [hw]), hc w hw⟩

private theorem exhaustedFive : search 5 words = false := by
  decide +kernel

/-- Even five words are impossible. The condition is directional on ordered
list pairs, so this applies in particular when the condition is imposed on
every ordered pair of distinct positions. -/
theorem noFiveWords (chosen : List Word) (length : chosen.length = 5)
    (pairwise : chosen.Pairwise fun a b => compatible a b = true) : False := by
  have h := search_complete chosen words pairwise (fun w _ => mem_words w)
  rw [length, exhaustedFive] at h
  exact Bool.noConfusion h

/-- The six-word obstruction used in the ternary-edge argument. -/
theorem noSixWords (chosen : List Word) (length : chosen.length = 6)
    (pairwise : chosen.Pairwise fun a b => compatible a b = true) : False := by
  apply noFiveWords (chosen.take 5)
  · simp [List.length_take, length]
  · exact pairwise.take

end AME86.TernaryEdges

#print axioms AME86.TernaryEdges.noFiveWords
#print axioms AME86.TernaryEdges.noSixWords
