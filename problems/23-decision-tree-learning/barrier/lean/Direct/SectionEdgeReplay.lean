import Direct.SectionEdgeFind
import Direct.SectionSpliceQueryBound

/-!
# Adaptive membership requests for one anchor

The same starting edge serves all trials. Each enabled proposal then
requires two labels, even if rejected. Agreement on the requested words
suffices to replay both the faces and the request set.
-/

open Finset UniformBarrier
namespace Direct.Section.Edge
open Splice

variable {I : Type} [DecidableEq I] [Fintype I] {f g : Event I} {v i : I}
    {x : Input I} {z : Tape I} {order : List I} {n m : ℕ} {V : Fin n → Input I}
    {T : Fin m → Tape I}

def probe (v : I) (z : Tape I) (x : Input I) (i : I) : Finset (Input I) :=
  if i ≠ v ∧ z (i, 0) = true then endpoints v (pin i (z (i, 1)) x) else ∅

def trace (f : Event I) (v : I) (z : Tape I) : Input I → List I → Finset (Input I)
  | _, [] => ∅
  | x, i :: l => probe v z x i ∪ trace f v z (attempt f v z x i) l

def requests (V : Fin n → Input I) (T : Fin m → Tape I) (f : Event I) (v : I)
    (order : List I) : Finset (Input I) :=
  (univ.biUnion fun a => endpoints v (V a)) ∪
    match firstEdge V f v with
    | none => ∅
    | some x => univ.biUnion fun a => trace f v (T a) x order

theorem trace_bound (f : Event I) (v : I) (z : Tape I) (x : Input I) (order : List I) :
    (trace f v z x order).card ≤ 2 * order.length := by
  induction order generalizing x with
  | nil => simp [trace]
  | cons i l ih =>
    have cap : (probe v z x i).card ≤ 2 := by
      unfold probe
      split
      · exact endpoints_bound _ _
      · simp
    rw [trace, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add cap (ih _))

omit [DecidableEq I] in
private theorem rows_bound {Q : Fin n → Finset (Input I)} {k : ℕ}
    (cap : ∀ a, (Q a).card ≤ k) : (univ.biUnion Q).card ≤ n * k := by
  refine card_biUnion_le.trans ((sum_le_sum fun a _ => cap a).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin]

theorem requests_bound (V : Fin n → Input I) (T : Fin m → Tape I) (f : Event I)
    (v : I) (order : List I) :
    (requests V T f v order).card ≤ n * 2 + m * (2 * order.length) := by
  unfold requests
  refine (card_union_le _ _).trans (Nat.add_le_add (rows_bound fun _ => endpoints_bound _ _) ?_)
  cases firstEdge V f v with
  | none => simp
  | some x => exact rows_bound fun _ => trace_bound _ _ _ _ _

theorem attempt_replay (agree : Replies f g (probe v z x i)) :
    attempt f v z x i = attempt g v z x i := by
  by_cases enabled : i ≠ v ∧ z (i, 0) = true
  · rw [probe, if_pos enabled] at agree
    simp only [attempt, agree.edge]
  simp only [attempt, ← and_assoc, enabled, false_and, if_false]

theorem trace_replay (agree : Replies f g (trace f v z x order)) :
    trace f v z x order = trace g v z x order ∧
      sweep f v z x order = sweep g v z x order := by
  induction order generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih =>
    rw [trace] at agree
    have eq := attempt_replay agree.left
    have tail := ih agree.right
    rw [trace, trace, tail.1, eq]
    exact ⟨rfl, by simpa only [sweep, List.foldl_cons, eq] using tail.2⟩

omit [DecidableEq I] [Fintype I] in
private theorem find_same (l : List (Input I)) (eq : ∀ y ∈ l, f y = g y) :
    l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.find?_cons, List.find?_cons, eq y List.mem_cons_self,
      ih fun u hu => eq u (List.mem_cons_of_mem y hu)]

theorem requests_replay (agree : Replies f g (requests V T f v order)) :
    requests V T f v order = requests V T g v order ∧
      ∀ a, run V f v (T a) order = run V g v (T a) order := by
  unfold requests at agree
  have start : firstEdge V f v = firstEdge V g v := by
    apply find_same
    intro y mem
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp mem
    exact (agree.left.row a).edge
  have rest := agree.right
  cases found : firstEdge V f v with
  | none => simp [run, requests, ← start, found]
  | some x =>
    rw [found] at rest
    have same (a : Fin m) := trace_replay (rest.row a)
    constructor
    · simp only [requests, ← start, found, fun a => (same a).1]
    intro a
    simp only [run, ← start, found, Option.map, trial, (same a).2]

end Direct.Section.Edge
