import StateAvoidance

namespace StateAvoidance.A5

/-- The known sharp five-state automaton, with letter rows baaed and acdeb. -/
def step (s : Fin 5) (a : Fin 2) : Fin 5 :=
  if a = 0 then ([1, 0, 0, 4, 3] : List (Fin 5))[s.val]'s.isLt
  else ([0, 2, 3, 4, 1] : List (Fin 5))[s.val]'s.isLt

/-- The reset word abaababbaba. -/
def reset : List (Fin 2) := [0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0]

/-- The shortest witness abaabbba. -/
def witness : List (Fin 2) := [0, 1, 0, 0, 1, 1, 1, 0]

def fromZero (s : Fin 5) : List (Fin 2) :=
  if s = 0 then [] else 0 :: List.replicate (s.val - 1) 1

private theorem resetToZero : ∀ s, run step s reset = 0 := by decide

private theorem fromZeroReaches : ∀ s, run step 0 (fromZero s) = s := by decide

theorem synchronizing : Synchronizing step := ⟨reset, 0, resetToZero⟩

theorem stronglyConnected : StronglyConnected step := by
  intro s t
  refine ⟨reset ++ fromZero t, ?_⟩
  change (reset ++ fromZero t).foldl step s = t
  rw [List.foldl_append]
  change run step (run step s reset) (fromZero t) = t
  rw [resetToZero]
  exact fromZeroReaches t

private def wordsUpTo : Nat → List (List (Fin 2))
  | 0 => [[]]
  | k + 1 => [] :: ((wordsUpTo k).map (0 :: ·) ++ (wordsUpTo k).map (1 :: ·))

private theorem memWordsUpTo {k : Nat} {w : List (Fin 2)} (short : w.length ≤ k) :
    w ∈ wordsUpTo k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons a w => simp at short
  | succ k ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons a w =>
      have tail : w ∈ wordsUpTo k := ih (Nat.le_of_succ_le_succ short)
      have cases : a = 0 ∨ a = 1 := by
        have small := a.isLt
        by_cases zero : a.val = 0
        · exact Or.inl (Fin.ext zero)
        · exact Or.inr (Fin.ext (show a.val = 1 by omega))
      rcases cases with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem tail))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem tail))

private def hitsZero (w : List (Fin 2)) : Bool :=
  (List.finRange 5).any (fun s => decide (run step s w = 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem computedHits : (wordsUpTo 7).all hitsZero = true := by decide

theorem noShorter (w : List (Fin 2)) (short : w.length < 8) : ¬ Avoids step 0 w := by
  have tested := (List.all_eq_true.mp computedHits) w (memWordsUpTo (by omega))
  obtain ⟨s, _, hit⟩ := List.any_eq_true.mp tested
  exact fun avoids => avoids s (of_decide_eq_true hit)

theorem witnessAvoids : witness.length = 8 ∧ Avoids step 0 witness := by
  change witness.length = 8 ∧ ∀ s : Fin 5, run step s witness ≠ 0
  decide

theorem exactDistance : ∃ w : List (Fin 2), w.length = 8 ∧ Avoids step 0 w ∧
    ∀ v, Avoids step 0 v → 8 ≤ v.length :=
  ⟨witness, witnessAvoids.1, witnessAvoids.2,
    fun v avoids => Nat.le_of_not_gt (fun short => noShorter v short avoids)⟩

end StateAvoidance.A5
