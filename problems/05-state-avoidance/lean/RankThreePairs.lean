import StateAvoidance

namespace StateAvoidance

/-- A word that sends both designated starting states away from the target. -/
def PairAvoids (step : S → A → S) (q x y : S) (w : List A) : Prop :=
  run step x w ≠ q ∧ run step y w ≠ q

def ShortestPairAvoider (step : S → A → S) (q x y : S) (w : List A) : Prop :=
  PairAvoids step q x y w ∧ ∀ v, PairAvoids step q x y v → w.length ≤ v.length

private theorem memFinRange (x : Fin n) : x ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  refine ⟨x.val, by simp, by simp⟩

private theorem pairAvoidsIff {step : S → A → S} {q : S}
    (p : S × S) (v : List A) :
    pairGoal q (run (pairStep step) p v) ↔ PairAvoids step q p.1 p.2 v := by
  rw [run_pair]
  rfl

private theorem earlyCodes {step : Fin n → A → Fin n} {q x y : Fin n} {w : List A}
    (shortest : ShortestPairAvoider step q x y w) (moves : ∃ a, step q a ≠ q) :
    ∃ early : List (Fin n), early.Nodup ∧ early.length = w.length - 1 ∧ q ∉ early ∧
      ∀ a, step q a ≠ q → ∀ z ∈ early, step z a = q := by
  obtain ⟨codes, distinct, length, records⟩ :=
    shortestCodes (samePairCode (step := step) q)
      ((pairAvoidsIff (x, y) w).mpr shortest.1)
      (fun v good => shortest.2 v ((pairAvoidsIff (x, y) v).mp good))
  let early := codes.take (w.length - 1)
  have fiber : ∀ a, step q a ≠ q → ∀ z ∈ early, step z a = q := by
    intro a hmove z mem
    obtain ⟨i, hi, equal⟩ := List.mem_iff_getElem.mp mem
    have hiLength : i < w.length - 1 := by
      have bound : early.length ≤ w.length - 1 := by simp [early, Nat.min_le_left]
      omega
    have hiCodes : i < codes.length := by omega
    have codeEqual : codes[i] = z := by
      simpa [early] using equal
    obtain ⟨p, v, rejected, code, _, remaining, minPath⟩ := records i hiCodes
    have noShortcut : ¬ PairAvoids step q p.1 p.2 [a] := by
      intro good
      have bound := minPath [a] ((pairAvoidsIff p [a]).mpr good)
      simp at bound
      omega
    apply Classical.byContradiction
    intro hz
    have all (s : Fin n) (member : s = p.1 ∨ s = p.2) : step s a ≠ q := by
      have hits := (inPair rejected s).mp member
      rw [code.trans codeEqual] at hits
      rcases hits with rfl | rfl
      · exact hmove
      · exact hz
    exact noShortcut ⟨all _ (Or.inl rfl), all _ (Or.inr rfl)⟩
  obtain ⟨a, ha⟩ := moves
  have missing : q ∉ early := fun h => ha (fiber a ha q h)
  refine ⟨early, distinct.sublist (List.take_sublist _ _), ?_, missing, fiber⟩
  simp [early, length, Nat.min_eq_left (Nat.sub_le _ _)]

private theorem lengthErasePair {q z : Fin n} (different : z ≠ q) :
    ((List.finRange n).erase q |>.erase z).length = n - 2 := by
  have hz : z ∈ (List.finRange n).erase q :=
    (List.mem_erase_of_ne different).mpr (memFinRange z)
  rw [List.length_erase_of_mem hz, List.length_erase_of_mem (memFinRange q)]
  simp only [List.length_finRange]
  omega

private theorem subsetErasePair {q z : Fin n} {codes : List (Fin n)}
    (hq : q ∉ codes) (hz : z ∉ codes) :
    codes ⊆ ((List.finRange n).erase q |>.erase z) := by
  intro s hs
  exact (List.mem_erase_of_ne (a := s) (b := z) (fun h => hz (h ▸ hs))).mpr
    ((List.mem_erase_of_ne (a := s) (b := q) (fun h => hq (h ▸ hs))).mpr (memFinRange s))

/-- If a shortest pair-avoiding word uses n letters, every letter moving the
target sends all other states to the target. In particular each such letter
has rank at most two. -/
theorem pairExtremalFiber {step : Fin n → A → Fin n}
    (hn : 2 ≤ n) {q x y : Fin n} {w : List A}
    (shortest : ShortestPairAvoider step q x y w) (length : w.length = n)
    (a : A) (moving : step q a ≠ q) (z : Fin n) (different : z ≠ q) :
    step z a = q := by
  obtain ⟨codes, distinct, size, missing, fiber⟩ := earlyCodes shortest ⟨a, moving⟩
  apply fiber a moving z
  apply Classical.byContradiction
  intro hz
  have bound := nodupLengthLe codes _ distinct (subsetErasePair missing hz)
  rw [lengthErasePair different, size, length] at bound
  omega

/-- If a shortest pair-avoiding word uses n−1 letters and every letter has
rank at least three, there is one common state t outside the fiber of the
target under every moving letter, in addition to the target itself. -/
theorem commonPairFiber {step : Fin n → A → Fin n}
    (hn : 3 ≤ n) {q x y : Fin n} {w : List A}
    (shortest : ShortestPairAvoider step q x y w) (length : w.length = n - 1)
    (moves : ∃ a, step q a ≠ q)
    (rankAtLeastThree : ∀ a u v, ∃ s, step s a ≠ u ∧ step s a ≠ v) :
    ∃ t : Fin n, t ≠ q ∧ ∀ a, step q a ≠ q →
      step t a ≠ q ∧ step t a ≠ step q a ∧
      ∀ z, z ≠ q → z ≠ t → step z a = q := by
  obtain ⟨codes, distinct, size, missing, fiber⟩ := earlyCodes shortest moves
  obtain ⟨a, moving⟩ := moves
  obtain ⟨t, other, distinctImage⟩ := rankAtLeastThree a q (step q a)
  have tq : t ≠ q := fun h => distinctImage (by rw [h])
  have tMissing : t ∉ codes := fun h => other (fiber a moving t h)
  have all : ∀ z, z ≠ q → z ≠ t → z ∈ codes := by
    intro z zq zt
    apply Classical.byContradiction
    intro zMissing
    let available := (List.finRange n).erase q |>.erase t
    have listed : z ∈ available :=
      (List.mem_erase_of_ne zt).mpr ((List.mem_erase_of_ne zq).mpr (memFinRange z))
    have members : codes ⊆ available.erase z := by
      intro s hs
      exact (List.mem_erase_of_ne (a := s) (b := z) (fun h => zMissing (h ▸ hs))).mpr
        (subsetErasePair missing tMissing hs)
    have bound := nodupLengthLe codes _ distinct members
    rw [List.length_erase_of_mem listed, lengthErasePair tq, size, length] at bound
    omega
  refine ⟨t, tq, ?_⟩
  intro b bmove
  obtain ⟨s, hs, hImage⟩ := rankAtLeastThree b q (step q b)
  have sq : s ≠ q := fun h => hImage (by rw [h])
  have st : s = t := by
    apply Classical.byContradiction
    intro h
    exact hs (fiber b bmove s (all s sq h))
  exact ⟨st ▸ hs, st ▸ hImage, fun z zq zt => fiber b bmove z (all z zq zt)⟩


private theorem letterMovesTarget {step : Fin n → A → Fin n}
    (hn : 2 ≤ n) (connected : StronglyConnected step) (q : Fin n) :
    ∃ a, step q a ≠ q := by
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, by omega⟩
  have two : first ≠ second := by
    intro equal
    exact Nat.noConfusion (congrArg Fin.val equal)
  have other : ∃ r : Fin n, r ≠ q := by
    by_cases h : first = q
    · exact ⟨second, h ▸ Ne.symm two⟩
    · exact ⟨first, h⟩
  obtain ⟨r, different⟩ := other
  obtain ⟨w, reaches⟩ := connected q r
  apply Classical.byContradiction
  intro noMove
  have each (a : A) : step q a = q := by
    apply Classical.byContradiction
    intro h
    exact noMove ⟨a, h⟩
  have fixes (u : List A) : run step q u = q := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      change run step (step q a) u = q
      rw [each, ih]
  exact different (reaches.symm.trans (fixes w))

/-- In the absence of a letter of rank at most two, the n-letter bound for
avoiding from two states improves to n−1. -/
theorem avoidFromTwoOfRankAtLeastThree {step : Fin n → A → Fin n}
    (hn : 2 ≤ n) (connected : StronglyConnected step) (sync : Synchronizing step)
    (rankAtLeastThree : ∀ a u v, ∃ s, step s a ≠ u ∧ step s a ≠ v)
    (q x y : Fin n) :
    ∃ w, w.length ≤ n - 1 ∧ PairAvoids step q x y w := by
  apply Classical.byContradiction
  intro noShort
  obtain ⟨w, bound, good⟩ := avoidFromTwo hn connected sync q x y
  have lower (v : List A) (valid : PairAvoids step q x y v) : n ≤ v.length := by
    apply Nat.le_of_not_gt
    intro short
    exact noShort ⟨v, by omega, valid⟩
  have exactLength : w.length = n := Nat.le_antisymm bound (lower w good)
  have shortest : ShortestPairAvoider step q x y w :=
    ⟨good, fun v valid => Nat.le_trans bound (lower v valid)⟩
  obtain ⟨a, moving⟩ := letterMovesTarget hn connected q
  obtain ⟨s, hq, hs⟩ := rankAtLeastThree a q (step q a)
  have different : s ≠ q := fun h => hs (by rw [h])
  exact hq (pairExtremalFiber hn shortest exactLength a moving s different)

end StateAvoidance
