import Direct.Pointer
import Barrier.Validation

/-!
A charge set for every representative of the explicit output tree.
No exponentially large list of padding assignments is enumerated.
The good slice used in the proof is not an input to the search.
-/

open Finset
open UniformBarrier
open scoped BigOperators

namespace Direct.Project

variable {I X : Type} [DecidableEq I] [DecidableEq X]

abbrev Hyp (I X : Type) := UniformBarrier.Tree (Padded I X)

theorem projects (t : Hyp I X) (z : Bool) (d : Input X) (x : Input I) (i : I) :
    Sum.inl i ∈ t.tested (extendInput z d x) ↔ i ∈ (t.onSlice z d).tested x := by
  induction t
  · simp [UniformBarrier.Tree.tested, UniformBarrier.Tree.onSlice]
  rename_i j l r hl hr
  rcases j with j | (_ | j)
  · cases h : x j <;> simp [UniformBarrier.Tree.tested, UniformBarrier.Tree.onSlice, extendInput,h,hl,hr]
  · cases z <;> simp_all [UniformBarrier.Tree.tested, UniformBarrier.Tree.onSlice, extendInput]
  cases h : d j <;> simp [UniformBarrier.Tree.tested, UniformBarrier.Tree.onSlice, extendInput,h,hl,hr]

variable [Fintype I] [Fintype X]

/-- Conditional error averaging, with the label flipped back on
the one-slice. All padding coordinates are included in the average. -/
theorem good_slice (f : Input I → Bool) (t : Hyp I X) {W : ℕ}
    (good : 4 * Validation.errors (balanced X f) t * 2^W < Fintype.card (Input (Padded I X))) :
    ∃ (z : Bool) (d : Input X), 4 * Validation.errors f (t.onSlice z d) * 2^W < Fintype.card (Input I) := by
  by_contra! all
  let loss := fun y => (t.run y != balanced X f y)
  have flip : ∀ a b z : Bool, ((a != z) != b) = (a != (b != z)) := by decide
  have part : ∀ v : Bool × Input X, Fintype.card (Input I) ≤
      4 * (univ.filter fun x => loss (extendInput v.1 v.2 x) = true).card * 2^W := by
    intro v
    simpa only [Validation.errors, UniformBarrier.Tree.slice_run, flip, loss, balanced, extendInput] using all v.1 v.2
  have total := sum_le_sum (s := univ) (fun v _ => part v)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, ← Finset.sum_mul, ← Finset.mul_sum, ← by_slices loss] at total
  apply (not_le.mpr good)
  rw [← Fintype.card_congr (paddedEquiv I X), Fintype.card_prod]
  exact total

end Direct.Project

namespace Direct.Pointer
open Direct.Project
set_option synthInstance.maxSize 4096

variable {R J X : Type} [Fintype R] [LinearOrder R] [Fintype J]
    [DecidableEq X] {p b : ℕ}

/-- Erase all dummy queries and the balancing bit in a transcript. -/
def rawPins (t : Hyp (Raw R b) X) (y : Input (Padded (Raw R b) X)) : Finset (Raw R b) :=
  univ.filter fun i : Raw R b => (Sum.inl i : Padded (Raw R b) X) ∈ t.tested y

def rowsAt (t : Hyp (Raw R b) X) (y : Input (Padded (Raw R b) X)) : Finset R :=
  (rawPins t y).image (charge (fun i => y (.inl i)))

def candidates (t : Hyp (Raw R b) X) : List (Finset R) :=
  t.reps.map (rowsAt t)

theorem count_candidates (t : Hyp (Raw R b) X) :
    (candidates t).length = t.leaves := by
  simp [candidates,UniformBarrier.Tree.reps_count]

theorem representative (t : Hyp (Raw R b) X) (x : Input (Padded (Raw R b) X)) :
    rowsAt t x ∈ candidates t := by
  obtain ⟨y, hy, agree⟩ := t.reps_cover x
  refine List.mem_map.mpr ⟨y,hy,?_⟩
  have follow := (t.follow x y agree).2
  unfold rowsAt rawPins
  rw [follow]
  apply Finset.image_congr
  intro i hi
  have eq := agree _ (mem_filter.mp hi).2
  rcases i with r | z
  · rfl
  simp only [charge, eq]

variable [Fintype X] (members : J → Finset R) (cluster : R → Fin p)
    (name : J → Input (Fin b))

/-- The search scans one charge set per leaf of the input tree, even
for a learner querying unused variables and repeating tests. -/
theorem find_cover {K W : ℕ} (fits : ∀ j, (support members cluster b j).card ≤ W)
    (nonempty : ∀ j, (members j).Nonempty) (rare : 2 * Fintype.card J ≤ 2^b)
    (t : Hyp (Raw R b) X) (small : 4*t.leaves ≤ 2^K)
    (acc : 4 * Validation.errors (balanced X (answer members cluster name)) t * 2^W <
      Fintype.card (Input (Padded (Raw R b) X))) :
    ∃ U ∈ candidates t, U.card ≤ K ∧ ∀ j, ∃ r ∈ U, r ∈ members j := by
  obtain ⟨z,d,good⟩ := good_slice _ t acc
  have cap := (Nat.mul_le_mul_left 4 (t.slice_size z d)).trans small
  obtain ⟨x,_,short,cover⟩ := extract members cluster name fits nonempty rare (t.onSlice z d) cap good
  refine ⟨rowsAt t (extendInput z d x),representative t _,?_⟩
  have eq : rawPins t (extendInput z d x) = (t.onSlice z d).tested x := by
    ext i
    simp only [rawPins,mem_filter,mem_univ,true_and,projects]
  unfold rowsAt
  rw [eq]
  exact ⟨card_image_le.trans short,cover⟩

end Direct.Pointer
