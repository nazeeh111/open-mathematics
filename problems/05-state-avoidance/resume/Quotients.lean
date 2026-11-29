import StateAvoidance

namespace StateAvoidance

def RespectsStep (project : S → T) (step : S → A → S)
    (quotientStep : T → A → T) : Prop :=
  ∀ s a, project (step s a) = quotientStep (project s) a

theorem projectRun {project : S → T} {step : S → A → S}
    {quotientStep : T → A → T} (respects : RespectsStep project step quotientStep)
    (s : S) (w : List A) :
    project (run step s w) = run quotientStep (project s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change project (run step (step s a) w) =
      run quotientStep (quotientStep (project s) a) w
    rw [ih, respects]

theorem quotientConnected {project : S → T} {step : S → A → S}
    {quotientStep : T → A → T} (onto : ∀ t, ∃ s, project s = t)
    (respects : RespectsStep project step quotientStep)
    (connected : StronglyConnected step) : StronglyConnected quotientStep := by
  intro x y
  obtain ⟨s, rfl⟩ := onto x
  obtain ⟨t, rfl⟩ := onto y
  obtain ⟨w, hw⟩ := connected s t
  exact ⟨w, (projectRun respects s w).symm.trans (congrArg project hw)⟩

theorem quotientSynchronizing {project : S → T} {step : S → A → S}
    {quotientStep : T → A → T} (onto : ∀ t, ∃ s, project s = t)
    (respects : RespectsStep project step quotientStep)
    (sync : Synchronizing step) : Synchronizing quotientStep := by
  obtain ⟨w, s, hs⟩ := sync
  refine ⟨w, project s, ?_⟩
  intro t
  obtain ⟨x, rfl⟩ := onto t
  exact (projectRun respects x w).symm.trans (congrArg project (hs x))

theorem liftsAvoidance {project : S → T} {step : S → A → S}
    {quotientStep : T → A → T} (respects : RespectsStep project step quotientStep)
    {q : S} {w : List A} (avoids : Avoids quotientStep (project q) w) :
    Avoids step q w := by
  intro s hits
  exact avoids (project s) ((projectRun respects s w).symm.trans (congrArg project hits))

theorem singletonFiberAvoidance {project : S → T} {step : S → A → S}
    {quotientStep : T → A → T} (onto : ∀ t, ∃ s, project s = t)
    (respects : RespectsStep project step quotientStep)
    {q : S} (fiber : ∀ s, project s = project q → s = q) (w : List A) :
    Avoids quotientStep (project q) w ↔ Avoids step q w := by
  refine ⟨liftsAvoidance respects, ?_⟩
  intro avoids t hits
  obtain ⟨s, rfl⟩ := onto t
  exact avoids s (fiber _ ((projectRun respects s w).trans hits))

def HasProperQuotient (step : Fin n → A → Fin n) : Prop :=
  ∃ m, 2 ≤ m ∧ m < n ∧ ∃ (project : Fin n → Fin m) (quotientStep : Fin m → A → Fin m),
    (∀ t, ∃ s, project s = t) ∧ RespectsStep project step quotientStep

theorem conjectureOfPrimitive
    (primitive : ∀ n k : Nat, 2 ≤ n → ∀ step : Fin n → Fin k → Fin n,
      StronglyConnected step → Synchronizing step → ¬ HasProperQuotient step →
      ∀ q, ∃ w, w.length ≤ 2 * n - 2 ∧ Avoids step q w) :
    Conjecture := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn step connected sync q
    classical
    by_cases reducible : HasProperQuotient step
    · obtain ⟨m, hm, smaller, project, quotientStep, onto, respects⟩ := reducible
      obtain ⟨w, bound, avoids⟩ := ih m smaller k hm quotientStep
        (quotientConnected onto respects connected)
        (quotientSynchronizing onto respects sync) (project q)
      exact ⟨w, by omega, liftsAvoidance respects avoids⟩
    · exact primitive n k hn step connected sync reducible q

def FixedPrefixFinish (step : S → A → S) (q x : S) (k : Nat) : Prop :=
  ∃ u a, (∀ b ∈ u, step q b = q) ∧ step q a ≠ q ∧
    step (run step x u) a ≠ q ∧ u.length + 1 ≤ k

private theorem fixedPrefixRun {step : S → A → S} {q : S} {u : List A}
    (fixes : ∀ b ∈ u, step q b = q) : run step q u = q := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change run step (step q a) u = q
    rw [fixes a (by simp)]
    exact ih (fun b hb => fixes b (List.mem_cons_of_mem a hb))

private theorem finishWord {step : S → A → S} {q x : S} {k : Nat}
    (finish : FixedPrefixFinish step q x k) :
    ∃ w, w.length ≤ k ∧ run step q w ≠ q ∧ run step x w ≠ q := by
  obtain ⟨u, a, fixes, moves, leaves, bound⟩ := finish
  refine ⟨u ++ [a], by simpa using bound, ?_, ?_⟩
  · simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change step (run step q u) a ≠ q
    rw [fixedPrefixRun fixes]
    exact moves
  · simpa [run, List.foldl_append] using leaves

private theorem extractPairNormalForm {step : S → A → S} {q x : S} (w : List A)
    (leavesQ : run step q w ≠ q) (leavesX : run step x w ≠ q) :
    FixedPrefixFinish step q x w.length ∨
      ∃ a, step q a ≠ q ∧
        FixedPrefixFinish step q (step q a) (w.length - 1) := by
  classical
  induction w generalizing x with
  | nil => exact False.elim (leavesQ rfl)
  | cons a w ih =>
    change run step (step q a) w ≠ q at leavesQ
    change run step (step x a) w ≠ q at leavesX
    by_cases fixes : step q a = q
    · rw [fixes] at leavesQ
      rcases ih leavesQ leavesX with direct | reset
      · obtain ⟨u, b, fixesAll, moves, leaves, bound⟩ := direct
        refine Or.inl ⟨a :: u, b, ?_, moves, leaves, ?_⟩
        · intro c member
          rcases List.mem_cons.mp member with rfl | tail
          · exact fixes
          · exact fixesAll _ tail
        · simp only [List.length_cons]
          omega
      · obtain ⟨b, moves, u, c, fixesAll, moveLast, leaves, bound⟩ := reset
        exact Or.inr ⟨b, moves, u, c, fixesAll, moveLast, leaves, by simp; omega⟩
    · by_cases hits : step x a = q
      · rw [hits] at leavesX
        rcases ih leavesX leavesQ with direct | reset
        · exact Or.inr ⟨a, fixes, by simpa using direct⟩
        · obtain ⟨b, moves, u, c, fixesAll, moveLast, leaves, bound⟩ := reset
          exact Or.inr ⟨b, moves, u, c, fixesAll, moveLast, leaves, by simp; omega⟩
      · exact Or.inl ⟨[], a, by simp, fixes, hits, by simp⟩

/-- Avoidance of a pair containing q either uses a fixing prefix then a move,
or can begin with a move before following such a prefix and final move. -/
theorem pairNormalForm {step : S → A → S} (q x : S) (k : Nat) :
    (∃ w, w.length ≤ k ∧ run step q w ≠ q ∧ run step x w ≠ q) ↔
    (FixedPrefixFinish step q x k ∨
      ∃ a, step q a ≠ q ∧ 0 < k ∧
        FixedPrefixFinish step q (step q a) (k - 1)) := by
  constructor
  · rintro ⟨w, bound, leavesQ, leavesX⟩
    rcases extractPairNormalForm w leavesQ leavesX with direct | reset
    · obtain ⟨u, b, fixesAll, moves, leaves, localBound⟩ := direct
      exact Or.inl ⟨u, b, fixesAll, moves, leaves, by omega⟩
    · obtain ⟨a, moves, u, b, fixesAll, moveLast, leaves, localBound⟩ := reset
      exact Or.inr ⟨a, moves, by omega, u, b, fixesAll, moveLast, leaves, by omega⟩
  · rintro (direct | ⟨a, moves, positive, finish⟩)
    · exact finishWord direct
    · classical
      by_cases hits : step x a = q
      · obtain ⟨w, length, leavesQ, leavesOther⟩ := finishWord finish
        exact ⟨a :: w, by simp; omega, leavesOther, by simpa [run, hits] using leavesQ⟩
      · exact ⟨[a], by simpa using positive, moves, hits⟩

end StateAvoidance
