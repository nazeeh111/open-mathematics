import StateAvoidance

namespace StateAvoidance.SharpSingular7

abbrev State := Fin 7
abbrev Letter := Fin 2
abbrev Word := List Letter
abbrev Image := List State

/-- The binary transition table with rows fdbcdbg and aagggfe. -/
def step (s : State) (a : Letter) : State :=
  if a = 0 then ([5, 3, 1, 2, 3, 1, 6] : List State)[s.val]'s.isLt
  else ([0, 0, 6, 6, 6, 5, 4] : List State)[s.val]'s.isLt

/-- The avoiding word aabaaaabaaab. -/
def witness : Word := [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1]

/-- The reset word aabaaaabaaabaaaab. -/
def reset : Word := witness ++ [0, 0, 0, 0, 1]

private def fromZero (t : State) : Word :=
  ([[], [0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0, 0, 1, 1], [0], [0, 0, 0, 1]]
    : List Word)[t.val]'t.isLt

private theorem resetToSix : ∀ s, run step s reset = 6 := by decide

private theorem resetStateToZero : run step 6 [1, 0, 0, 0, 1] = 0 := by decide

private theorem fromZeroReaches : ∀ t, run step 0 (fromZero t) = t := by decide

theorem synchronizing : Synchronizing step := ⟨reset, 6, resetToSix⟩

theorem stronglyConnected : StronglyConnected step := by
  intro s t
  refine ⟨reset ++ [1, 0, 0, 0, 1] ++ fromZero t, ?_⟩
  unfold run
  simp only [List.foldl_append]
  change run step (run step (run step s reset) [1, 0, 0, 0, 1]) (fromZero t) = t
  rw [resetToSix, resetStateToZero, fromZeroReaches]

private def full : Image := List.finRange 7

/-- Represent each image by the list of its states in increasing order. -/
private def advance (xs : Image) (a : Letter) : Image :=
  full.filter (fun t => (xs.map (fun s => step s a)).contains t)

private theorem memAdvance {t : State} {xs : Image} {a : Letter} :
    t ∈ advance xs a ↔ ∃ s ∈ xs, step s a = t := by
  have all : t ∈ full := by
    apply List.mem_iff_getElem.mpr
    exact ⟨t.val, by simp [full], by simp [full]⟩
  simp [advance, all, List.mem_map]

private def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

private theorem memDedup [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [dedup]
    split
    · simp only [List.mem_cons, ih]
      rename_i member
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ member) id⟩
    · simp [ih]

private def frontier : Nat → List Image
  | 0 => [full]
  | k + 1 =>
    dedup (frontier k ++ (frontier k).flatMap (fun xs => [advance xs 0, advance xs 1]))

private theorem frontierStep {k : Nat} {xs : Image}
    (member : xs ∈ frontier k) (a : Letter) :
    advance xs a ∈ frontier (k + 1) := by
  have binary : ∀ a : Letter, a = 0 ∨ a = 1 := by decide
  apply memDedup.mpr
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨xs, member, ?_⟩
  rcases binary a with rfl | rfl <;> simp

private theorem frontierMono {k : Nat} {xs : Image} (member : xs ∈ frontier k) :
    xs ∈ frontier (k + 1) :=
  memDedup.mpr (List.mem_append_left _ member)

private theorem foldMember {k : Nat} {xs : Image} (member : xs ∈ frontier k) (w : Word) :
    w.foldl advance xs ∈ frontier (k + w.length) := by
  induction w generalizing k xs with
  | nil => simpa using member
  | cons a w ih =>
    have index : k + 1 + w.length = k + (a :: w).length := by
      simp only [List.length_cons]
      omega
    rw [← index]
    exact ih (frontierStep member a)

private theorem foldMemberUpTo (w : Word) {k : Nat} (short : w.length ≤ k) :
    w.foldl advance full ∈ frontier k := by
  induction k with
  | zero =>
    have length : w.length = 0 := Nat.eq_zero_of_le_zero short
    have member := foldMember (k := 0) (xs := full) (by simp [frontier]) w
    simpa [length] using member
  | succ k ih =>
    by_cases shorter : w.length ≤ k
    · exact frontierMono (ih shorter)
    · have length : w.length = k + 1 := by omega
      have member := foldMember (k := 0) (xs := full) (by simp [frontier]) w
      simpa [length] using member

private theorem memFold {t : State} {xs : Image} {w : Word} :
    t ∈ w.foldl advance xs ↔ ∃ s ∈ xs, run step s w = t := by
  induction w generalizing xs with
  | nil => simp [run]
  | cons a w ih =>
    change (_ ∈ w.foldl advance (advance xs a)) ↔
      ∃ s ∈ xs, run step (step s a) w = t
    rw [ih]
    constructor
    · rintro ⟨y, hy, reaches⟩
      obtain ⟨s, hs, rfl⟩ := memAdvance.mp hy
      exact ⟨s, hs, reaches⟩
    · rintro ⟨s, hs, reaches⟩
      exact ⟨step s a, memAdvance.mpr ⟨s, hs, rfl⟩, reaches⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem allHit : (frontier 11).all (fun xs => xs.contains 6) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem noneReset :
    (frontier 16).all (fun xs => xs.any (fun x => xs.any (fun y => decide (x ≠ y)))) = true := by decide

theorem noShorterAvoider (w : Word) (short : w.length < 12) : ¬ Avoids step 6 w := by
  have hit := List.all_eq_true.mp allHit _ (foldMemberUpTo w (by omega))
  obtain ⟨s, _, hs⟩ := memFold.mp (List.contains_iff_mem.mp hit)
  exact fun avoids => avoids s hs

theorem noShorterReset (w : Word) (short : w.length < 17) :
    ¬ ∃ t, ∀ s, run step s w = t := by
  rintro ⟨t, resets⟩
  have tested := List.all_eq_true.mp noneReset _ (foldMemberUpTo w (by omega))
  obtain ⟨x, hx, existsOther⟩ := List.any_eq_true.mp tested
  obtain ⟨y, hy, distinct⟩ := List.any_eq_true.mp existsOther
  obtain ⟨sx, _, reachesX⟩ := memFold.mp hx
  obtain ⟨sy, _, reachesY⟩ := memFold.mp hy
  exact (of_decide_eq_true distinct)
    (reachesX.symm.trans ((resets sx).trans ((resets sy).symm.trans reachesY)))

theorem witnessAvoids : witness.length = 12 ∧ Avoids step 6 witness := by
  change witness.length = 12 ∧ ∀ s : State, run step s witness ≠ 6
  decide

theorem exactDistance : ∃ w : Word, w.length = 12 ∧ Avoids step 6 w ∧
    ∀ v, Avoids step 6 v → 12 ≤ v.length :=
  ⟨witness, witnessAvoids.1, witnessAvoids.2,
    fun v avoids => Nat.le_of_not_gt (fun h => noShorterAvoider v h avoids)⟩

theorem exactResetDistance : ∃ w : Word, w.length = 17 ∧ (∃ t, ∀ s, run step s w = t) ∧
    ∀ v : Word, (∃ t, ∀ s, run step s v = t) → 17 ≤ v.length :=
  ⟨reset, by decide, ⟨6, resetToSix⟩,
    fun v resets => Nat.le_of_not_gt (fun h => noShorterReset v h resets)⟩

end StateAvoidance.SharpSingular7
