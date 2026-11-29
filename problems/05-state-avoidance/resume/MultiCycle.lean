import StateAvoidance

namespace StateAvoidance

private theorem shortestWitness {P : Nat → Prop} (existsWitness : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  classical
  obtain ⟨k, hk⟩ := existsWitness
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hasSmaller : ∃ j, j < k ∧ P j
    · obtain ⟨j, smaller, hj⟩ := hasSmaller
      exact ih j smaller hj
    · exact ⟨k, hk, fun j hj => Nat.le_of_not_gt (fun shorter => hasSmaller ⟨j, shorter, hj⟩)⟩

/-- A nonempty list of distinct states contained in a proper basin can reach
its exterior within one plus the difference of their cardinalities. -/
theorem escapeBasin {step : Fin n → A → Fin n} (connected : StronglyConnected step)
    {R B : List (Fin n)} (nonempty : R ≠ []) (distinct : R.Nodup)
    (inside : R ⊆ B) (proper : ∃ y, y ∉ B) :
    ∃ x ∈ R, ∃ w, run step x w ∉ B ∧ w.length + R.length ≤ B.length + 1 := by
  classical
  have reachable : ∃ k, ∃ x ∈ R, ∃ w, run step x w ∉ B ∧ w.length = k := by
    cases R with
    | nil => exact False.elim (nonempty rfl)
    | cons x R =>
      obtain ⟨y, hy⟩ := proper
      obtain ⟨w, path⟩ := connected x y
      exact ⟨w.length, x, by simp, w, path ▸ hy, rfl⟩
  obtain ⟨k, ⟨x, hx, w, leaves, length⟩, minimum⟩ := shortestWitness reachable
  obtain ⟨codes, distinctCodes, codeLength, records⟩ :=
    shortestCodes (code := id) (goal := fun y => y ∉ B)
      (fun s t _ _ equal v success => by
        change s = t at equal
        subst t
        exact success)
      leaves (fun v success => length ▸ minimum _ ⟨x, hx, v, success, rfl⟩)
  have noEarlierRoot : ∀ z ∈ codes.tail, z ∈ B ∧ z ∉ R := by
    intro z hz
    obtain ⟨i, hi, getZ⟩ := List.mem_iff_getElem.mp hz
    have index : i + 1 < codes.length := by
      simp only [List.length_tail] at hi
      omega
    obtain ⟨y, v, rejects, same, succeeds, remaining, _⟩ := records (i + 1) index
    have equal : y = z := same.trans (List.getElem_tail hi).symm |>.trans getZ
    subst y
    refine ⟨Classical.byContradiction rejects, ?_⟩
    intro root
    have bound := minimum _ ⟨z, root, v, succeeds, rfl⟩
    omega
  have tailDistinct : codes.tail.Nodup := by
    cases codes with
    | nil => simp
    | cons head tail => exact (List.nodup_cons.mp distinctCodes).2
  have combined : (codes.tail ++ R).Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨tailDistinct, distinct, fun z hz y hy e =>
      (noEarlierRoot z hz).2 (e.symm ▸ hy)⟩
  have included : codes.tail ++ R ⊆ B := by
    intro z hz
    rcases List.mem_append.mp hz with tail | root
    · exact (noEarlierRoot z tail).1
    · exact inside root
  have count := nodupLengthLe (codes.tail ++ R) B combined included
  simp only [List.length_append, List.length_tail] at count
  exact ⟨x, hx, w, leaves, by omega⟩

private theorem finiteRangeDistinct (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj smaller equal
  have indices := congrArg Fin.val equal
  simpa using (Nat.ne_of_lt smaller) (by simpa using indices)

private theorem missingPhase {R : List S} {phase : S → Option (Fin m)}
    (few : (R.filterMap phase).length < m) :
    ∃ p : Fin m, ∀ s ∈ R, phase s ≠ some p := by
  classical
  apply Classical.byContradiction
  intro noMissing
  have contains : List.finRange m ⊆ R.filterMap phase := by
    intro p _
    apply Classical.byContradiction
    intro absent
    apply noMissing
    exact ⟨p, fun s hs hphase => absent (List.mem_filterMap.mpr ⟨s, hs, hphase⟩)⟩
  have count := nodupLengthLe (List.finRange m) (R.filterMap phase)
    (finiteRangeDistinct m) contains
  simp at count
  omega

private theorem filterMapShorter {R : List S} {phase : S → Option T}
    {x : S} (hx : x ∈ R) (none : phase x = none) :
    (R.filterMap phase).length < R.length := by
  induction R with
  | nil => simp at hx
  | cons y R ih =>
    rcases List.mem_cons.mp hx with rfl | tail
    · simp only [List.filterMap_cons, none, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filterMap_le phase R)
    · specialize ih tail
      cases h : phase y with
      | none => simpa [h] using Nat.lt_trans ih (Nat.lt_succ_self _)
      | some p => simpa [h] using Nat.succ_lt_succ ih

/-- Cycle phases increment by one modulo m, while omitted phases stay absent
outside the basin. The enumeration supplies no word-length premise. -/
def HasCyclePhase (step : S → A → S) (a : A) (phase : S → Option (Fin m)) : Prop :=
  ∀ x, phase (step x a) =
    (phase x).map fun p => ⟨(p.val + 1) % m, Nat.mod_lt _ (by have := p.isLt; omega)⟩

private theorem phasePower {step : S → A → S} {a : A} {phase : S → Option (Fin m)}
    (cycle : HasCyclePhase step a phase) (x : S) (k : Nat) :
    (phase (run step x (List.replicate k a))).map Fin.val =
      (phase x).map (fun p => (p.val + k) % m) := by
  induction k generalizing x with
  | zero =>
    cases h : phase x with
    | none => simp [run, h]
    | some p => simp [run, h, Nat.mod_eq_of_lt p.isLt]
  | succ k ih =>
    rw [List.replicate_succ]
    change (phase (run step (step x a) (List.replicate k a))).map Fin.val = _
    rw [ih, cycle]
    cases h : phase x with
    | none => simp
    | some p => simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k, Nat.add_comm 1, Nat.add_left_comm]

private theorem phaseRotation {m : Nat} (p target : Fin m) :
    ∃ k, k < m ∧ (p.val + k) % m = target.val := by
  have hp := p.isLt
  have ht := target.isLt
  by_cases before : p.val ≤ target.val
  · refine ⟨target.val - p.val, by omega, ?_⟩
    rw [show p.val + (target.val - p.val) = target.val by omega, Nat.mod_eq_of_lt ht]
  · refine ⟨m + target.val - p.val, by omega, ?_⟩
    rw [show p.val + (m + target.val - p.val) = m + target.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt ht]

private theorem phaseRotationInjective {m : Nat} {p s : Fin m} {k : Nat}
    (hk : k < m) (same : (p.val + k) % m = (s.val + k) % m) : p = s := by
  have hp := p.isLt
  have hs := s.isLt
  apply Fin.ext
  have modCases (x : Fin m) : (x.val + k) % m =
      if x.val + k < m then x.val + k else x.val + k - m := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · have hx := x.isLt
      rw [show x.val + k = m + (x.val + k - m) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      omega
  rw [modCases p, modCases s] at same
  split at same <;> split at same <;> omega

/-- Any absent phase can be rotated to the designated target phase in at
most m−1 steps, without making an occupied phase hit the target. -/
theorem avoidFromAbsentPhase {step : S → A → S} {a : A} {phase : S → Option (Fin m)}
    (cycle : HasCyclePhase step a phase) {q : S} {target : Fin m}
    (targetPhase : phase q = some target) {R : List S} {p : Fin m}
    (absent : ∀ x ∈ R, phase x ≠ some p) :
    ∃ k, k < m ∧ ∀ x ∈ R, run step x (List.replicate k a) ≠ q := by
  obtain ⟨k, hk, aims⟩ := phaseRotation p target
  refine ⟨k, hk, ?_⟩
  intro x hx hits
  have phaseAtEnd := phasePower cycle x k
  rw [hits, targetPhase] at phaseAtEnd
  cases initial : phase x with
  | none => simp [initial] at phaseAtEnd
  | some s =>
    have equality : target.val = (s.val + k) % m := by simpa [initial] using phaseAtEnd
    exact absent x hx (by rw [initial, phaseRotationInjective hk (equality.symm.trans aims.symm)])

theorem avoidFromMissingPhase {step : S → A → S} {a : A} {phase : S → Option (Fin m)}
    (cycle : HasCyclePhase step a phase) {q : S} {target : Fin m}
    (targetPhase : phase q = some target) {R : List S}
    (few : (R.filterMap phase).length < m) :
    ∃ k, k < m ∧ ∀ x ∈ R, run step x (List.replicate k a) ≠ q := by
  obtain ⟨_, absent⟩ := missingPhase few
  exact avoidFromAbsentPhase cycle targetPhase absent

private theorem appendWord (step : S → A → S) (s : S) (u v : List A) :
    run step s (u ++ v) = run step (run step s u) v :=
  List.foldl_append

/-- A short prefix covering fewer than m states can be followed by at most
m−1 powers of the designated letter. -/
theorem avoidAfterSmallImage {step : S → A → S} {a : A} {phase : S → Option (Fin m)}
    (cycle : HasCyclePhase step a phase) {q : S} {target : Fin m}
    (targetPhase : phase q = some target) {u : List A} {R : List S}
    (covers : ∀ s, run step s u ∈ R) (few : R.length < m) :
    ∃ w, w.length ≤ u.length + (m - 1) ∧ Avoids step q w := by
  have short := Nat.lt_of_le_of_lt (List.length_filterMap_le phase R) few
  obtain ⟨k, hk, avoids⟩ := avoidFromMissingPhase cycle targetPhase short
  refine ⟨u ++ List.replicate k a, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · intro s
    rw [appendWord]
    exact avoids _ (covers s)

/-- A prefix of rank at most m can be followed by at most the cardinality
of a proper m-cycle basin to avoid any state of the cycle. -/
theorem avoidAfterSmallImageInProperBasin {step : Fin n → A → Fin n}
    (connected : StronglyConnected step) {a : A} {phase : Fin n → Option (Fin m)}
    (cycle : HasCyclePhase step a phase) {q : Fin n} {target : Fin m}
    (targetPhase : phase q = some target)
    {u : List A} {R B : List (Fin n)} (distinct : R.Nodup) (covers : ∀ s, run step s u ∈ R)
    (rankBound : R.length ≤ m) (basin : ∀ x, x ∈ B ↔ phase x ≠ none)
    (proper : ∃ y, y ∉ B) :
    ∃ w, w.length ≤ u.length + B.length ∧ Avoids step q w := by
  classical
  have cycleSize : m ≤ B.length := by
    apply Nat.le_of_not_gt
    intro tooSmall
    obtain ⟨p, absent⟩ := missingPhase
      (Nat.lt_of_le_of_lt (List.length_filterMap_le phase B) tooSmall)
    obtain ⟨k, _, reaches⟩ := phaseRotation target p
    let x := run step q (List.replicate k a)
    have phaseValue := phasePower cycle q k
    change (phase x).map Fin.val = _ at phaseValue
    rw [targetPhase] at phaseValue
    have present : phase x = some p := by
      cases hx : phase x with
      | none => simp [hx] at phaseValue
      | some y =>
        have equal : y.val = p.val := by simpa [hx, reaches] using phaseValue
        exact congrArg some (Fin.ext equal)
    exact absent x ((basin x).mpr (by simp [present])) present
  by_cases few : (R.filterMap phase).length < m
  · obtain ⟨k, hk, avoids⟩ := avoidFromMissingPhase cycle targetPhase few
    refine ⟨u ++ List.replicate k a, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · intro s
      rw [appendWord]
      exact avoids _ (covers s)
  · have exactRank : R.length = m := by
      have := List.length_filterMap_le phase R
      omega
    have nonempty : R ≠ [] := by
      intro h
      have := target.isLt
      simp [h] at exactRank
      omega
    have inside : R ⊆ B := by
      intro x hx
      apply (basin x).mpr
      intro h
      have := filterMapShorter hx h
      omega
    obtain ⟨x, hx, v, leaves, cost⟩ := escapeBasin connected nonempty distinct inside proper
    let next := R.map (fun s => run step s v)
    have nextLength : next.length = m := by simp [next, exactRank]
    have missing : phase (run step x v) = none := by
      apply Classical.byContradiction
      exact fun present => leaves ((basin _).mpr present)
    have member : run step x v ∈ next := List.mem_map.mpr ⟨x, hx, rfl⟩
    have nextFew : (next.filterMap phase).length < m :=
      Nat.lt_of_lt_of_eq (filterMapShorter member missing) nextLength
    obtain ⟨k, hk, avoids⟩ := avoidFromMissingPhase cycle targetPhase nextFew
    refine ⟨(u ++ v) ++ List.replicate k a, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · intro s
      rw [appendWord, appendWord]
      exact avoids _ (List.mem_map.mpr ⟨_, covers s, rfl⟩)

/-- In particular, a rank-at-most-cycle-length image reached within n−1
letters suffices for the 2n−2 bound on a target in a proper basin. -/
theorem avoidBoundInProperBasin {step : Fin n → A → Fin n}
    (connected : StronglyConnected step) {a : A} {phase : Fin n → Option (Fin m)}
    (cycle : HasCyclePhase step a phase) {q : Fin n} {target : Fin m}
    (targetPhase : phase q = some target)
    {u : List A} {R B : List (Fin n)} (distinct : R.Nodup) (basinDistinct : B.Nodup)
    (covers : ∀ s, run step s u ∈ R) (prefixBound : u.length ≤ n - 1)
    (rankBound : R.length ≤ m) (basin : ∀ x, x ∈ B ↔ phase x ≠ none)
    (proper : ∃ y, y ∉ B) :
    ∃ w, w.length ≤ 2 * n - 2 ∧ Avoids step q w := by
  obtain ⟨w, cost, avoids⟩ := avoidAfterSmallImageInProperBasin
    connected cycle targetPhase distinct covers rankBound basin proper
  obtain ⟨y, hy⟩ := proper
  have full : ∀ x : Fin n, x ∈ List.finRange n := by
    intro x
    exact List.mem_iff_getElem.mpr ⟨x.val, by simp, by simp⟩
  have inside : B ⊆ (List.finRange n).erase y := by
    intro x hx
    have different : x ≠ y := fun e => hy (e ▸ hx)
    exact (List.mem_erase_of_ne different).mpr (full x)
  have basinSize := nodupLengthLe B _ basinDistinct inside
  rw [List.length_erase_of_mem (full y)] at basinSize
  simp only [List.length_finRange] at basinSize
  exact ⟨w, by omega, avoids⟩

end StateAvoidance
