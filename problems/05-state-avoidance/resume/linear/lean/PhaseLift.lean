import StateAvoidance

namespace StateAvoidance.OneCluster

/-- A collision in a map from cycle indices to phases leaves a phase unused. -/
theorem omittedPhaseOfCollision {m : Nat} {image : Fin m → Fin m}
    {x y : Fin m} (different : x ≠ y) (collision : image x = image y) :
    ∃ p : Fin m, ∀ c, image c ≠ p := by
  classical
  apply Classical.byContradiction
  intro missing
  have onto : ∀ p, ∃ c, image c = p := by
    intro p
    apply Classical.byContradiction
    intro absent
    exact missing ⟨p, fun c h => absent ⟨c, h⟩⟩
  let choosePreimage (p : Fin m) : Fin m := Classical.choose (onto p)
  have rightInverse (p : Fin m) : image (choosePreimage p) = p :=
    Classical.choose_spec (onto p)
  have injective : ∀ ⦃a b⦄, choosePreimage a = choosePreimage b → a = b := by
    intro a b eq
    calc
      a = image (choosePreimage a) := (rightInverse a).symm
      _ = image (choosePreimage b) := congrArg image eq
      _ = b := rightInverse b
  let available := List.finRange m
  let chosen := available.map choosePreimage
  have inAvailable (c : Fin m) : c ∈ available := by
    apply List.mem_iff_getElem.mpr
    exact ⟨c.val, by simp [available], by simp [available]⟩
  have distinct : chosen.Nodup := by
    change (available.map choosePreimage).Pairwise _
    rw [List.pairwise_map]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj before eq
    have values := congrArg Fin.val (injective eq)
    simp [available] at values
    omega
  have choosesAll (c : Fin m) : c ∈ chosen := by
    apply Classical.byContradiction
    intro absent
    have subset : chosen ⊆ available.erase c := by
      intro v hv
      apply (List.mem_erase_of_ne (show v ≠ c from fun eq => absent (eq ▸ hv))).mpr
      exact inAvailable v
    have bound := StateAvoidance.nodupLengthLe chosen (available.erase c) distinct subset
    have hc : c ∈ available := inAvailable c
    rw [List.length_erase_of_mem hc] at bound
    have positive := List.length_pos_of_mem hc
    simp [chosen, available] at bound positive
    omega
  have canonical (c : Fin m) : choosePreimage (image c) = c := by
    obtain ⟨p, _, eq⟩ := List.mem_map.mp (choosesAll c)
    have sameIndex : p = image c := (rightInverse p).symm.trans (congrArg image eq)
    rwa [sameIndex] at eq
  apply different
  rw [← canonical x, ← canonical y, collision]

private theorem run_append (step : S → A → S) (s : S) (u v : List A) :
    run step s (u ++ v) = run step (run step s u) v :=
  List.foldl_append

def iterate (rotate : C → C) : Nat → C → C
  | 0, c => c
  | i + 1, c => iterate rotate i (rotate c)

/-- Iterating the letter rotates the phase by the corresponding iterate. -/
theorem phase_run_replicate {step : S → A → S} {a : A}
    {phase : S → C} {rotate : C → C}
    (commutes : ∀ s, phase (step s a) = rotate (phase s)) (i : Nat) (s : S) :
    phase (run step s (List.replicate i a)) =
      iterate rotate i (phase s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    change phase (run step (step s a) (List.replicate i a)) =
      iterate rotate i (rotate (phase s))
    rw [ih, commutes]

private theorem iterate_injective {rotate : C → C}
    (injective : ∀ ⦃c p⦄, rotate c = rotate p → c = p) (i : Nat) :
    ∀ ⦃c p⦄, iterate rotate i c = iterate rotate i p → c = p := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => exact fun _ _ h => injective (ih h)


private theorem run_replicate_succ_end (step : S → A → S) (a : A) (d : Nat) (s : S) :
    run step (step s a) (List.replicate d a) = step (run step s (List.replicate d a)) a := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    change run step (step (step s a) a) (List.replicate d a) =
      step (run step (step s a) (List.replicate d a)) a
    exact ih (step s a)

private theorem run_cycle_replicate {step : S → A → S} {a : A}
    {cycle : C → S} {rotate : C → C}
    (cycleStep : ∀ c, step (cycle c) a = cycle (rotate c)) (d : Nat) (c : C) :
    run step (cycle c) (List.replicate d a) = cycle (iterate rotate d c) := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    change run step (step (cycle c) a) (List.replicate d a) =
      cycle (iterate rotate d (rotate c))
    rw [cycleStep, ih]

/-- The phase at a state is the unique cycle index with the same depth-d image. -/
theorem existsPhase {step : S → A → S} {a : A} {d : Nat}
    {cycle : C → S} {rotate : C → C}
    (cycleInjective : ∀ ⦃c p⦄, cycle c = cycle p → c = p)
    (cycleStep : ∀ c, step (cycle c) a = cycle (rotate c))
    (enters : ∀ s, ∃ c, run step s (List.replicate d a) = cycle c)
    (rotateInjective : ∀ ⦃c p⦄, rotate c = rotate p → c = p)
    (rotateSurjective : ∀ p, ∃ c, rotate c = p) :
    ∃ phase : S → C,
      (∀ c, phase (cycle c) = c) ∧
      (∀ s, phase (step s a) = rotate (phase s)) := by
  have iterateSurjective (i : Nat) (p : C) : ∃ c, iterate rotate i c = p := by
    induction i with
    | zero => exact ⟨p, rfl⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨c, hc⟩ := rotateSurjective j
      exact ⟨c, by simpa [iterate, hc] using hj⟩
  have matching (s : S) : ∃ c, run step s (List.replicate d a) =
      run step (cycle c) (List.replicate d a) := by
    obtain ⟨p, hp⟩ := enters s
    obtain ⟨c, hc⟩ := iterateSurjective d p
    exact ⟨c, by rw [run_cycle_replicate cycleStep, hc, hp]⟩
  let phase (s : S) : C := Classical.choose (matching s)
  have matchDepth (s : S) : run step s (List.replicate d a) =
      run step (cycle (phase s)) (List.replicate d a) :=
    Classical.choose_spec (matching s)
  have injectiveDepth ⦃c p : C⦄
      (eq : run step (cycle c) (List.replicate d a) =
        run step (cycle p) (List.replicate d a)) : c = p := by
    rw [run_cycle_replicate cycleStep, run_cycle_replicate cycleStep] at eq
    exact iterate_injective rotateInjective d (cycleInjective eq)
  refine ⟨phase, fun c => injectiveDepth (matchDepth (cycle c)).symm, ?_⟩
  intro s
  apply injectiveDepth
  calc
    run step (cycle (phase (step s a))) (List.replicate d a) =
        run step (step s a) (List.replicate d a) := (matchDepth (step s a)).symm
    _ = step (run step s (List.replicate d a)) a := run_replicate_succ_end step a d s
    _ = step (run step (cycle (phase s)) (List.replicate d a)) a :=
      congrArg (fun x => step x a) (matchDepth s)
    _ = run step (step (cycle (phase s)) a) (List.replicate d a) :=
      (run_replicate_succ_end step a d (cycle (phase s))).symm
    _ = run step (cycle (rotate (phase s))) (List.replicate d a) := by rw [cycleStep]

/-- Move a missing phase to a desired cycle state, after the prefix enters the cycle. -/
theorem liftOmittedPhase {step : S → A → S} {a : A} {m d i : Nat}
    {cycle : Fin m → S} {phase : S → Fin m} {rotate : Fin m → Fin m}
    {p q : Fin m} {w : List A}
    (enters : ∀ s, ∃ c, run step s (List.replicate d a) = cycle c)
    (aligned : ∀ c, phase (cycle c) = c)
    (commutes : ∀ s, phase (step s a) = rotate (phase s))
    (injective : ∀ ⦃c j⦄, rotate c = rotate j → c = j)
    (missing : ∀ c, phase (run step (cycle c) w) ≠ p)
    (rotatesToTarget : iterate rotate i p = q) :
    Avoids step (cycle q) (List.replicate d a ++ w ++ List.replicate i a) := by
  intro s hits
  obtain ⟨c, hc⟩ := enters s
  rw [run_append, run_append, hc] at hits
  have phaseEq := congrArg phase hits
  rw [phase_run_replicate commutes, aligned, ← rotatesToTarget] at phaseEq
  exact missing c (iterate_injective injective i phaseEq)

/-- Conditional form of the assembled one-cluster argument. The short word
with a phase collision is an input. The span argument supplying it is separate. -/
theorem avoidCycleOfShortCollision {step : S → A → S} {a : A} {n m d : Nat}
    {cycle : Fin m → S} {phase : S → Fin m} {rotate : Fin m → Fin m}
    (largeCycle : 2 ≤ m) (tailBudget : d + m ≤ n)
    (enters : ∀ s, ∃ c, run step s (List.replicate d a) = cycle c)
    (aligned : ∀ c, phase (cycle c) = c)
    (commutes : ∀ s, phase (step s a) = rotate (phase s))
    (injective : ∀ ⦃c j⦄, rotate c = rotate j → c = j)
    (transitive : ∀ p q, ∃ i < m, iterate rotate i p = q)
    (shortCollision : ∃ (w : List A) (x y : Fin m),
      w.length ≤ n - m + 1 ∧ x ≠ y ∧
        phase (run step (cycle x) w) = phase (run step (cycle y) w))
    (q : Fin m) :
    ∃ w, w.length ≤ 2 * n - 2 ∧ Avoids step (cycle q) w := by
  obtain ⟨w, x, y, length, different, collision⟩ := shortCollision
  obtain ⟨p, missing⟩ := omittedPhaseOfCollision (image := fun c =>
    phase (run step (cycle c) w)) different collision
  obtain ⟨i, hi, rotatesToTarget⟩ := transitive p q
  refine ⟨List.replicate d a ++ w ++ List.replicate i a, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · exact liftOmittedPhase enters aligned commutes injective missing rotatesToTarget

/-- Numerical stopping argument for the span filtration. The callers must
supply monotonicity, permanent stabilization and the kernel dimension bound. -/
theorem shortWitnessFromRankGrowth {n m : Nat} {rank : Nat → Nat} {witness : Nat → Prop}
    (nonemptyCycle : 1 ≤ m) (cycleBound : m ≤ n)
    (startRank : m - 1 ≤ rank 0)
    (monotone : ∀ k, rank k ≤ rank (k + 1))
    (stabilizes : ∀ k, ¬ witness k → rank k = rank (k + 1) →
      ∀ j, ¬ witness j)
    (kernelBound : ∀ k, ¬ witness k → rank k ≤ n - 1)
    (eventualWitness : ∃ k, witness k) :
    ∃ k ≤ n - m + 1, witness k := by
  apply Classical.byContradiction
  intro noShort
  have noBounded (k : Nat) (bound : k ≤ n - m + 1) : ¬ witness k :=
    fun good => noShort ⟨k, bound, good⟩
  obtain ⟨t, witnessAtT⟩ := eventualWitness
  have growth (k : Nat) (bound : k ≤ n - m + 1) : m - 1 + k ≤ rank k := by
    induction k with
    | zero => simpa using startRank
    | succ k ih =>
      have smaller : k ≤ n - m + 1 := by omega
      have lower := ih smaller
      have grows : rank k < rank (k + 1) := by
        have nondecreasing := monotone k
        apply Nat.lt_of_le_of_ne nondecreasing
        intro equal
        exact stabilizes k (noBounded k smaller) equal t witnessAtT
      omega
  have lower := growth (n - m + 1) (Nat.le_refl _)
  have upper := kernelBound (n - m + 1) (noBounded _ (Nat.le_refl _))
  omega

def PhaseCollisionWithin (step : S → A → S) (cycle : Fin m → S)
    (phase : S → Fin m) (k : Nat) : Prop :=
  ∃ (w : List A) (x y : Fin m), w.length ≤ k ∧ x ≠ y ∧
    phase (run step (cycle x) w) = phase (run step (cycle y) w)

/-- The rank assumptions in this theorem are the linear-algebra obligations
for the filtration of centered phase columns. Synchronization gives the eventual
phase collision, so the numerical bound applies to a concrete word predicate. -/
theorem avoidCycleOfPhaseRank {step : S → A → S} {a : A} {n m d : Nat}
    {cycle : Fin m → S} {phase : S → Fin m} {rotate : Fin m → Fin m}
    {rank : Nat → Nat}
    (largeCycle : 2 ≤ m) (tailBudget : d + m ≤ n)
    (enters : ∀ s, ∃ c, run step s (List.replicate d a) = cycle c)
    (aligned : ∀ c, phase (cycle c) = c)
    (commutes : ∀ s, phase (step s a) = rotate (phase s))
    (injective : ∀ ⦃c j⦄, rotate c = rotate j → c = j)
    (transitive : ∀ p q, ∃ i < m, iterate rotate i p = q)
    (sync : Synchronizing step)
    (startRank : m - 1 ≤ rank 0)
    (monotone : ∀ k, rank k ≤ rank (k + 1))
    (stabilizes : ∀ k, ¬ PhaseCollisionWithin step cycle phase k →
      rank k = rank (k + 1) → ∀ j, ¬ PhaseCollisionWithin step cycle phase j)
    (kernelBound : ∀ k, ¬ PhaseCollisionWithin step cycle phase k → rank k ≤ n - 1)
    (q : Fin m) :
    ∃ w, w.length ≤ 2 * n - 2 ∧ Avoids step (cycle q) w := by
  let witness := PhaseCollisionWithin step cycle phase
  have eventual : ∃ k, witness k := by
    obtain ⟨w, t, resets⟩ := sync
    let x : Fin m := ⟨0, by omega⟩
    let y : Fin m := ⟨1, by omega⟩
    have different : x ≠ y := by
      intro eq
      have values := congrArg Fin.val eq
      simp [x, y] at values
    exact ⟨w.length, w, x, y, Nat.le_refl _, different,
      congrArg phase ((resets (cycle x)).trans (resets (cycle y)).symm)⟩
  obtain ⟨k, bound, w, x, y, length, different, collision⟩ :=
    shortWitnessFromRankGrowth (witness := witness) (by omega) (by omega) startRank
      monotone stabilizes kernelBound eventual
  exact avoidCycleOfShortCollision largeCycle tailBudget enters aligned commutes injective
    transitive ⟨w, x, y, Nat.le_trans length bound, different, collision⟩ q

#print axioms omittedPhaseOfCollision
#print axioms existsPhase
#print axioms liftOmittedPhase
#print axioms avoidCycleOfShortCollision
#print axioms shortWitnessFromRankGrowth
#print axioms avoidCycleOfPhaseRank

end StateAvoidance.OneCluster
