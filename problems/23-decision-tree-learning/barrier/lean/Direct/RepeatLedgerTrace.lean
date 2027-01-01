import Direct.RepeatLedgerTables

/-!
# Following outside names along an arrival path

For each face reached by a sequence of free, sufficiently influential
questions, keep only the steps outside B. Just before such a step the
pins outside B are exactly the earlier outside names with their final
values. Pins inside B can be added between steps, so their free sets
shrink without needing to record when those additions took place.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Ledger

open Cut (Face pin)
variable {I : Type} [DecidableEq I] [Fintype I]

/-- A step with enough conditional influence for an outside symbol. -/
def Likely (f : Input I → Bool) (D L : ℕ) (F : Face I) (i : I) : Prop :=
  1 ≤ (2 : ℝ)^L * score f D F i

/-- A face can have many arrival orders. Only one is needed. -/
inductive Arrives (f : Input I → Bool) (D L : ℕ) : Face I → Prop
  | root : Arrives f D L (fun _ => none)
  | step {F i} (b : Bool) : Arrives f D L F → F i = none →
      Likely f D L F i → Arrives f D L (pin F i b)

variable {f : Input I → Bool} {D L t : ℕ} {B : Finset I} {F : Face I}
  {w : Fin t → I} {G : Fin t → Face I}

/-- The word w lists the names. G records the actual prefixes seen
just before each name is asked. -/
structure Trace (f : Input I → Bool) (D L : ℕ) (B : Finset I) (F : Face I)
    {t : ℕ} (w : Fin t → I) (G : Fin t → Face I) : Prop where
  count : t = (mask F \ B).card
  outside : ∀ h, w h ∉ B
  names : ∀ i, i ∉ B → (F i ≠ none ↔ ∃ h, w h = i)
  earlier : ∀ h i, i ∉ B → (G h i ≠ none ↔ ∃ k, k < h ∧ w k = i)
  pins : ∀ h i, G h i ≠ none → G h i = F i
  nested : ∀ h k, h ≤ k → ∀ i, G h i ≠ none → G k i ≠ none
  likely : ∀ h, Likely f D L (G h) (w h)

omit [Fintype I] in
theorem pin_old {i j : I} (b : Bool) (fresh : F i = none) (set : F j ≠ none) :
    F j = pin F i b j := by
  have ne : j ≠ i := fun e => set (e.symm ▸ fresh)
  simp [pin, ne]

theorem Trace.inside (a : Trace f D L B F w G) {i : I}
    (b : Bool) (fresh : F i = none) (inside : i ∈ B) :
    Trace f D L B (pin F i b) w G := by
  have same : mask (pin F i b) \ B = mask F \ B := by
    rw [pin_mask]
    ext j
    by_cases e : j = i <;> simp [e, inside]
  refine ⟨a.count.trans (congrArg Finset.card same.symm), a.outside, ?_,
    a.earlier, ?_, a.nested, a.likely⟩
  · intro j hj
    have ne : j ≠ i := by rintro rfl; exact hj inside
    simpa [pin, ne] using a.names j hj
  intro h j hj
  have e := a.pins h j hj
  exact e.trans (pin_old b fresh (e ▸ hj))

omit [Fintype I] [DecidableEq I] in
theorem before_last (w : Fin t → I) (i j : I) (h : Fin (t+1)) :
    (∃ k, k < h ∧ (Fin.snoc (α := fun _ => I) w i : Fin (t+1) → I) k = j) ↔
      (∃ k : Fin t, k.castSucc < h ∧ w k = j) := by
  constructor
  · rintro ⟨k, lt, eq⟩
    obtain ⟨u, rfl⟩ := Fin.eq_castSucc_of_ne_last (lt_of_lt_of_le lt (Fin.le_last h)).ne
    exact ⟨u, lt, by simpa only [Fin.snoc_castSucc] using eq⟩
  rintro ⟨k, lt, eq⟩
  exact ⟨k.castSucc, lt, by simpa only [Fin.snoc_castSucc] using eq⟩

theorem Trace.append (a : Trace f D L B F w G) {i : I}
    (b : Bool) (fresh : F i = none) (out : i ∉ B) (ok : Likely f D L F i) :
    Trace f D L B (pin F i b) (Fin.snoc (α := fun _ => I) w i : Fin (t+1) → I)
      (Fin.snoc (α := fun _ => Face I) G F : Fin (t+1) → Face I) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have eq : mask (pin F i b) \ B = insert i (mask F \ B) := by
      rw [pin_mask]
      ext j
      by_cases e : j = i <;> simp [e, out]
    have new : i ∉ mask F \ B := by simp [mask_mem, fresh]
    rw [eq, card_insert_of_not_mem new, a.count]
  · intro h
    refine Fin.lastCases ?_ (fun k => ?_) h
    · simpa only [Fin.snoc_last] using out
    simpa only [Fin.snoc_castSucc] using a.outside k
  · intro j hj
    by_cases e : j = i
    · subst j
      exact iff_of_true (by simp [pin]) ⟨Fin.last t, Fin.snoc_last _ _⟩
    simp only [pin, Function.update_of_ne e, a.names j hj]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k.castSucc, by simpa only [Fin.snoc_castSucc] using hk⟩
    rintro ⟨k, hk⟩
    have ne : k ≠ Fin.last t := by
      intro eq
      rw [eq, Fin.snoc_last] at hk
      exact e hk.symm
    obtain ⟨u, rfl⟩ := Fin.eq_castSucc_of_ne_last ne
    exact ⟨u, by simpa only [Fin.snoc_castSucc] using hk⟩
  · intro h j hj
    rw [before_last]
    refine Fin.lastCases ?_ (fun k => ?_) h
    · simpa only [Fin.snoc_last, Fin.castSucc_lt_last, true_and] using a.names j hj
    simpa only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff] using a.earlier k j hj
  · intro h j
    refine Fin.lastCases ?_ (fun k => ?_) h
    · rw [Fin.snoc_last]
      exact pin_old b fresh
    rw [Fin.snoc_castSucc]
    intro old
    have e := a.pins k j old
    exact e.trans (pin_old b fresh (e ▸ old))
  · intro h k
    refine Fin.lastCases ?_ (fun v => ?_) k
    · intro _ j
      rw [Fin.snoc_last]
      refine Fin.lastCases ?_ (fun u => ?_) h
      · rw [Fin.snoc_last]
        exact id
      rw [Fin.snoc_castSucc]
      intro old
      exact (a.pins u j old) ▸ old
    intro le
    obtain ⟨u, rfl⟩ := Fin.eq_castSucc_of_ne_last
      (lt_of_le_of_lt le (Fin.castSucc_lt_last v)).ne
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact a.nested u v (Fin.castSucc_le_castSucc_iff.mp le)
  intro h
  refine Fin.lastCases ?_ (fun k => ?_) h
  · simpa only [Fin.snoc_last] using ok
  simpa only [Fin.snoc_castSucc] using a.likely k

/-- Induction through the whole path, retaining no symbol for an
inside step and appending exactly one symbol for an outside step. -/
theorem Arrives.trace (arr : Arrives f D L F) (B : Finset I) :
    ∃ (t : ℕ) (w : Fin t → I) (G : Fin t → Face I), Trace f D L B F w G := by
  induction arr with
  | root =>
    refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun h => Fin.elim0 h, ?_,
      fun h => Fin.elim0 h, fun h => Fin.elim0 h, fun h => Fin.elim0 h,
      fun h => Fin.elim0 h⟩
    · simp [mask]
    simp
  | @step F i b _ fresh ok ih =>
    obtain ⟨t, w, G, a⟩ := ih
    by_cases inside : i ∈ B
    · exact ⟨t, w, G, a.inside b fresh inside⟩
    exact ⟨t+1, _, _, a.append b fresh inside ok⟩

end Direct.Repetition.Ledger
