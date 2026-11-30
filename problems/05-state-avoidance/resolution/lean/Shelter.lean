import AutomatonWord
import BitWitness
import BranchInterval
import GateAction

namespace StateAvoidance.Counterexample

private def shelterLength (count : Nat) : Nat :=
  match count with
  | 0 => 432
  | 1 => 144
  | 2 => 48
  | _ => 16

private theorem shelterBounds (e : Nat) : 16 ≤ shelterLength e := by
  cases e with
  | zero => decide
  | succ e =>
    cases e with
    | zero => decide
    | succ e =>
      cases e with
      | zero => decide
      | succ e => exact Nat.le_refl 16

private theorem shelterShrink (e : Nat) (he : e < 3) :
    3 * shelterLength (e + 1) = shelterLength e := by
  have choices : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases choices with (rfl | rfl | rfl) <;> decide

private theorem strideCases (s : Nat) (hs : s < 3) :
    2 ^ s = 1 ∨ 2 ^ s = 2 ∨ 2 ^ s = 4 := by
  have choices : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases choices with (rfl | rfl | rfl) <;> decide

private theorem shelterSpan (e s : Nat) (he : e < 3) (hs : s ≤ e) :
    3 * shelterLength (e + 1) * 2 ^ s ≤ 512 := by
  have choices : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases choices with (rfl | rfl | rfl)
  · have h : s = 0 := by omega
    subst s
    decide
  · have h : s = 0 ∨ s = 1 := by omega
    rcases h with (rfl | rfl) <;> decide
  · have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h with (rfl | rfl | rfl) <;> decide

private def affine (reads offset x : Nat) : Nat :=
  (2 ^ reads * x + offset) % 512

private theorem affineBound (s c x : Nat) : affine s c x < 512 :=
  Nat.mod_lt _ (by decide)

private theorem affineShift (s c x k : Nat) :
    (affine s c x + k) % 512 = affine s (c + k) x := by
  unfold affine
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem affineDouble (s c x : Nat) :
    2 * affine s c x % 512 = affine (s + 1) (2 * c) x := by
  unfold affine
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc,
    Nat.mul_comm 2 (2 ^ s)]

private def highHistory (offsets : Nat → Nat) (reads x : Nat) : Prop :=
  ∀ i, i < reads → 8 ≤ affine i (offsets i) x % 16

private structure ShelterData (windows : List Nat) where
  low : Nat
  reads : Nat
  posOffset : Nat
  queryOffset : Nat → Nat
  readsBound : reads ≤ windows.countP expensive
  intervalBound : low + shelterLength (windows.countP expensive) ≤ 512
  runOf :
    ∀ x, low ≤ x → x < low + shelterLength (windows.countP expensive) →
      highHistory queryOffset reads x →
      run step (outerAt x) (windows.flatMap blockWord) = outerAt (affine reads posOffset x)

private theorem runSnoc (s : State) (windows : List Nat) (k : Nat) :
    run step s ((windows ++ [k]).flatMap blockWord) =
      block k (run step s (windows.flatMap blockWord)) := by
  rw [List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, runAppend, runBlock]

private def initialShelter : ShelterData [] where
  low := 0
  reads := 0
  posOffset := 0
  queryOffset := fun _ => 0
  readsBound := by decide
  intervalBound := by decide
  runOf := by
    intro x _ hx _
    change outerAt x = outerAt (affine 0 0 x)
    have h : x < 512 := Nat.lt_trans hx (by decide : 432 < 512)
    simp [affine, Nat.mod_eq_of_lt h]

private def extendMiss {windows : List Nat} (d : ShelterData windows)
    (k low : Nat) (hle : d.low ≤ low)
    (hsub : low + shelterLength ((windows ++ [k]).countP expensive) ≤
      d.low + shelterLength (windows.countP expensive))
    (miss : ∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
      block k (outerAt (affine d.reads d.posOffset x)) =
        outerAt ((affine d.reads d.posOffset x + k) % 512)) :
    ShelterData (windows ++ [k]) where
  low := low
  reads := d.reads
  posOffset := d.posOffset + k
  queryOffset := d.queryOffset
  readsBound := by
    rw [List.countP_append]
    exact Nat.le_trans d.readsBound (Nat.le_add_right _ _)
  intervalBound := Nat.le_trans hsub d.intervalBound
  runOf := by
    intro x hx₀ hx₁ history
    rw [runSnoc, d.runOf x (Nat.le_trans hle hx₀) (Nat.lt_of_lt_of_le hx₁ hsub) history,
      miss x hx₀ hx₁, affineShift]

private def extendHit {windows : List Nat} (d : ShelterData windows)
    (k low : Nat) (hexp : expensive k = true) (hle : d.low ≤ low)
    (hsub : low + shelterLength ((windows ++ [k]).countP expensive) ≤
      d.low + shelterLength (windows.countP expensive))
    (hit : ∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
      8 ≤ affine d.reads (d.posOffset + k) x % 16 →
      block k (outerAt (affine d.reads d.posOffset x)) =
        outerAt (2 * affine d.reads (d.posOffset + k) x % 512)) :
    ShelterData (windows ++ [k]) where
  low := low
  reads := d.reads + 1
  posOffset := 2 * (d.posOffset + k)
  queryOffset := fun i => if i = d.reads then d.posOffset + k else d.queryOffset i
  readsBound := by
    simp only [List.countP_append, List.countP_singleton, hexp, if_true]
    exact Nat.add_le_add_right d.readsBound 1
  intervalBound := Nat.le_trans hsub d.intervalBound
  runOf := by
    intro x hx₀ hx₁ history
    have hprior : highHistory d.queryOffset d.reads x := by
      intro i hi
      have h := history i (Nat.lt_trans hi (Nat.lt_succ_self _))
      simpa only [if_neg (Nat.ne_of_lt hi)] using h
    have hnew : 8 ≤ affine d.reads (d.posOffset + k) x % 16 := by
      have h := history d.reads (Nat.lt_succ_self _)
      simpa only [if_pos rfl] using h
    rw [runSnoc, d.runOf x (Nat.le_trans hle hx₀) (Nat.lt_of_lt_of_le hx₁ hsub) hprior,
      hit x hx₀ hx₁ hnew, affineDouble]

private theorem extendBound (xs ys : List Nat) :
    xs.countP expensive ≤ (xs ++ ys).countP expensive := by
  rw [List.countP_append]
  exact Nat.le_add_right _ _

private theorem turnBit (s c x k : Nat) :
    (affine s c x + k) % 16 = affine s (c + k) x % 16 := by
  rw [← Nat.mod_mod_of_dvd (affine s c x + k) (show 16 ∣ 512 by decide), affineShift]

private def extendWindow {windows : List Nat} (d : ShelterData windows)
    (k low : Nat) (hexp : expensive k = true) (hle : d.low ≤ low)
    (hsub : low + shelterLength ((windows ++ [k]).countP expensive) ≤
      d.low + shelterLength (windows.countP expensive))
    (singleRegion :
      (∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
        ¬ InWindow k (affine d.reads d.posOffset x)) ∨
      (∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
        InWindow k (affine d.reads d.posOffset x))) :
    Nonempty (ShelterData (windows ++ [k])) := by
  cases singleRegion with
  | inl hm =>
    exact ⟨extendMiss d k low hle hsub
      (fun x hlo hhi => gateMiss _ _ (affineBound _ _ _) (hm x hlo hhi))⟩
  | inr hh =>
    refine ⟨extendHit d k low hexp hle hsub ?_⟩
    intro x hlo hhi hbit
    have rawBit : 8 ≤ (affine d.reads d.posOffset x + k) % 16 := by
      rw [turnBit]
      exact hbit
    rw [gateHitHigh _ _ (affineBound _ _ _) (hh x hlo hhi) rawBit,
      ← Nat.mul_mod_mod, affineShift]

private theorem expensiveRange {k : Nat} (h : expensive k = true) :
    8705 ≤ k % 10240 ∧ k % 10240 ≤ 9727 := by
  exact of_decide_eq_true h

private theorem cheapRange {k : Nat} (h : expensive k ≠ true) :
    ¬ (8705 ≤ k % 10240 ∧ k % 10240 ≤ 9727) := by
  intro range
  exact h (decide_eq_true range)

private theorem extendOne {windows : List Nat} (d : ShelterData windows) (k : Nat)
    (small : (windows ++ [k]).countP expensive ≤ 3) :
    Nonempty (ShelterData (windows ++ [k])) := by
  by_cases hexp : expensive k = true
  · let e := windows.countP expensive
    let L := shelterLength (e + 1)
    have count : (windows ++ [k]).countP expensive = e + 1 := by
      simp only [List.countP_append, List.countP_singleton, hexp, if_true, e]
    have he : e < 3 := by omega
    have span : 3 * L = shelterLength e := shelterShrink e he
    have lp : 0 < L := Nat.lt_of_lt_of_le (by decide) (shelterBounds (e + 1))
    have rs : d.reads < 3 := Nat.lt_of_le_of_lt d.readsBound he
    have hspan : 3 * L * 2 ^ d.reads ≤ 512 := shelterSpan e d.reads he d.readsBound
    let t := k % 10240
    have hr : 8705 ≤ t ∧ t ≤ 9727 := expensiveRange hexp
    by_cases before : t ≤ 9216
    · obtain ⟨low, hlo, hb, side⟩ := BranchInterval.uniformChunk d.low L
        (2 ^ d.reads) d.posOffset (9216 - t) lp (strideCases d.reads rs) hspan
      have hs : low + shelterLength ((windows ++ [k]).countP expensive) ≤
          d.low + shelterLength (windows.countP expensive) := by
        rw [count, ← span]
        exact hb
      refine extendWindow d k low hexp hlo hs ?_
      rcases side with (below | above)
      · left
        intro x hx₀ hx₁
        rw [count] at hx₁
        have b : affine d.reads d.posOffset x < 9216 - t := below x hx₀ hx₁
        change ¬ (9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728)
        omega
      · right
        intro x hx₀ hx₁
        rw [count] at hx₁
        have a : 9216 - t ≤ affine d.reads d.posOffset x := above x hx₀ hx₁
        have bound := affineBound d.reads d.posOffset x
        change 9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728
        omega
    · obtain ⟨low, hlo, hb, side⟩ := BranchInterval.uniformChunk d.low L
        (2 ^ d.reads) d.posOffset (9728 - t) lp (strideCases d.reads rs) hspan
      have hs : low + shelterLength ((windows ++ [k]).countP expensive) ≤
          d.low + shelterLength (windows.countP expensive) := by
        rw [count, ← span]
        exact hb
      refine extendWindow d k low hexp hlo hs ?_
      rcases side with (below | above)
      · right
        intro x hx₀ hx₁
        rw [count] at hx₁
        have b : affine d.reads d.posOffset x < 9728 - t := below x hx₀ hx₁
        change 9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728
        omega
      · left
        intro x hx₀ hx₁
        rw [count] at hx₁
        have a : 9728 - t ≤ affine d.reads d.posOffset x := above x hx₀ hx₁
        change ¬ (9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728)
        omega
  · have hsub : d.low + shelterLength ((windows ++ [k]).countP expensive) ≤
        d.low + shelterLength (windows.countP expensive) := by
      simp only [List.countP_append, List.countP_singleton, hexp, if_false, Nat.add_zero]
      exact Nat.le_refl _
    exact ⟨extendMiss d k d.low (Nat.le_refl _) hsub
      (fun x _ _ => gateCheap _ _ (affineBound _ _ _) (cheapRange hexp))⟩

private theorem extendAll (ys : List Nat) (xs : List Nat) (d : ShelterData xs)
    (small : (xs ++ ys).countP expensive ≤ 3) : Nonempty (ShelterData (xs ++ ys)) := by
  induction ys generalizing xs with
  | nil => simpa only [List.append_nil] using Nonempty.intro d
  | cons k ys ih =>
    have eq : xs ++ k :: ys = (xs ++ [k]) ++ ys := by simp only [List.append_assoc, List.singleton_append]
    rw [eq] at small ⊢
    obtain ⟨next⟩ := extendOne d k (Nat.le_trans (extendBound (xs ++ [k]) ys) small)
    exact ih (xs ++ [k]) next small

/-- With at most three preceding expensive windows, some initially present
outer anchor survives them and reaches the target at the final active gate. -/
theorem activeShelter (xs : List Nat) (small : xs.countP expensive ≤ 3)
    (k : Nat) (active : k % 10240 = 9216) :
    ∃ j : Fin 512, run step (outerAt j.val) (xs.flatMap blockWord ++ blockWord k) = .q := by
  have nonempty : Nonempty (ShelterData xs) := by
    simpa only [List.nil_append] using extendAll xs [] initialShelter small
  obtain ⟨d⟩ := nonempty
  have readsSmall : d.reads < 4 := Nat.lt_succ_of_le (Nat.le_trans d.readsBound small)
  let offset : Nat → Nat := fun i =>
    if i = d.reads then d.posOffset + k else d.queryOffset i
  obtain ⟨x, hlo, h16, hprior, hfinal⟩ :=
    BitWitness.earlierHighFinalLowMod512 d.low d.reads readsSmall offset
  have hx : x < d.low + shelterLength (xs.countP expensive) :=
    Nat.lt_of_lt_of_le h16 (Nat.add_le_add_left (shelterBounds _) _)
  have hx512 : x < 512 := Nat.lt_of_lt_of_le hx d.intervalBound
  have hhistory : highHistory d.queryOffset d.reads x := by
    intro i hi
    simpa only [offset, if_neg (Nat.ne_of_lt hi)] using hprior i hi
  have hbit : (affine d.reads d.posOffset x + k) % 16 < 8 := by
    rw [turnBit]
    simpa only [offset, if_pos rfl] using hfinal
  refine ⟨⟨x, hx512⟩, ?_⟩
  rw [runAppend, d.runOf x hlo hx hhistory, runBlock]
  exact gateActiveLow _ _ (affineBound _ _ _) active hbit

end StateAvoidance.Counterexample
