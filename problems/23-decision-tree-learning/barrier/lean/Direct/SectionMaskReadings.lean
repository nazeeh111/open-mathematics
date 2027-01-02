import Direct.SectionMaskTree
import Direct.SectionMaskUniform

/-!
# Reading a window on two full Boolean inputs

The same pair of complete words is used for every mask. When one window
is fixed, each coordinate of each reading is either prescribed by the
window or copied from one of those words. A decision tree for a trial
entry therefore keeps its leaf bound after this substitution.
-/

open Finset UniformBarrier
open Direct.Fit (Regular)
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Growth (Word Block writeBits readBits entries)

variable {H Y I X : Type} {k r s : ℕ}

/-- One pair of complete inputs, with internal and exterior bits separated. -/
abbrev Coordinates (H Y : Type) := (H ⊕ H) ⊕ (Y ⊕ Y)

def unpack : Input (Coordinates H Y) ≃ FullSeeds H Y where
  toFun x := (fun i => x (.inl (.inl i)), fun i => x (.inl (.inr i)),
    fun i => x (.inr (.inl i)), fun i => x (.inr (.inr i)))
  invFun p := Sum.elim (Sum.elim p.1 p.2.1) (Sum.elim p.2.2.1 p.2.2.2)
  left_inv := by
    intro x
    funext i
    rcases i with (i | i) | (i | i) <;> rfl
  right_inv := by
    rintro ⟨h, h', y, y'⟩
    rfl

/-- The observed and discarded parts of a complete input pair. -/
def separate (E : Finset Y) : Input (Coordinates H Y) ≃ Seeds H E × Shared E :=
  unpack.trans (splitSeed E)

private def endpoint {C : Finset H} (D : Finset H) (E : Finset Y) (c : Word C)
    (side : Bool) (x : Input (Coordinates H Y)) : Input (H ⊕ Y) :=
  let z := (separate E x).1
  Sum.elim (writeBits C c (if side then overwrite D z.1 z.2.1 else z.1))
    (merge E (z.2.2.1, if side then z.2.2.2.2 else z.2.2.2.1))

private theorem endpoint_wiring {C : Finset H} (D : Finset H) (E : Finset Y)
    (c : Word C) (side : Bool) : Wiring (endpoint D E c side) := by
  rintro (i | i)
  · by_cases hc : i ∈ C
    · exact .inl ⟨c ⟨i, hc⟩, fun x => by simp [endpoint, writeBits, hc]⟩
    right
    cases side with
    | false =>
        refine ⟨.inl (.inl i), fun x => ?_⟩
        simp only [endpoint, Sum.elim_inl, writeBits, dif_neg hc, Bool.false_eq_true, if_false]
        rfl
    | true =>
        by_cases hd : i ∈ D
        · refine ⟨.inl (.inr i), fun x => ?_⟩
          simp only [endpoint, Sum.elim_inl, overwrite, writeBits, readBits, dif_neg hc,
            dif_pos hd, if_true]
          rfl
        · refine ⟨.inl (.inl i), fun x => ?_⟩
          simp only [endpoint, Sum.elim_inl, overwrite, writeBits, dif_neg hc, dif_neg hd, if_true]
          rfl
  · right
    by_cases he : i ∈ E
    · cases side with
      | false =>
          refine ⟨.inr (.inl i), fun x => ?_⟩
          simp only [endpoint, Sum.elim_inr, merge_fresh he, Bool.false_eq_true, if_false]
          rfl
      | true =>
          refine ⟨.inr (.inr i), fun x => ?_⟩
          simp only [endpoint, Sum.elim_inr, merge_fresh he, if_true]
          rfl
    · refine ⟨.inr (.inl i), fun x => ?_⟩
      simp only [endpoint, Sum.elim_inr, merge_shared he]
      rfl

/-- A tree bound for each restriction to one old row and one trial column. -/
def ColumnTrees (s : ℕ) (f : I → Word H → Word Y → Fin r → Bool) : Prop :=
  ∀ i j, Readable s (fun x : Input (H ⊕ Y) => f i (x ∘ Sum.inl) (x ∘ Sum.inr) j)

/-- One label is specified by its side, comparison row, tuple member and column. -/
abbrev Label (k r : ℕ) := Bool × Fin (k + 1) × Fin k × Fin r

variable {C : Finset H} {f : I → Word H → Word Y → Fin r → Bool}

private def reading (f : I → Word H → Word Y → Fin r → Bool)
    (D : Finset H) (E : Finset Y) (a : Witness k (Word C) I)
    (l : Label k r) (x : Input (Coordinates H Y)) : Bool :=
  let z := endpoint D E (a l.2.1).1.1 l.1 x
  f ((a l.2.1).1.2 l.2.2.1) (z ∘ Sum.inl) (z ∘ Sum.inr) l.2.2.2

private theorem reading_small (trees : ColumnTrees s f) (D : Finset H) (E : Finset Y)
    (a : Witness k (Word C) I) (l : Label k r) : Readable s (reading f D E a l) :=
  (trees ((a l.2.1).1.2 l.2.2.1) l.2.2.2).wire (endpoint_wiring D E (a l.2.1).1.1 l.1)

variable [Fintype H] [Fintype Y]

private theorem reading_determines (f : I → Word H → Word Y → Fin r → Bool)
    (D : Finset H) (E : Finset Y) (a : Witness k (Word C) I)
    (x y : Input (Coordinates H Y))
    (agree : ∀ l, reading f D E a l x = reading f D E a l y) :
    (separate E x).1 ∈ windowEvent k (entries f) C D E a ↔
      (separate E y).1 ∈ windowEvent k (entries f) C D E a := by
  let block (z : Input (Coordinates H Y)) (side : Bool) (c : Word C) : Block I r :=
    let w := endpoint D E c side z
    entries f (w ∘ Sum.inl) (w ∘ Sum.inr)
  have same (side : Bool) (i : Fin (k + 1)) (t : Fin k) :
      (block x side (a i).1.1).row ((a i).1.2 t) =
      (block y side (a i).1.1).row ((a i).1.2 t) := by
    funext j
    exact congrArg (fun b : Bool => if b then (1 : ℚ) else 0) (agree (side, i, t, j))
  simp only [windowEvent, mem_filter, mem_univ, true_and]
  change rowRank (window k (block x false) (block x true) a) = k + 1 ↔
    rowRank (window k (block y false) (block y true) a) = k + 1
  rw [window_congr a (same false) (same true)]

/-- The discrepancy loss is the leaf bound raised to the number of labels
of one window. It is independent of the total number of old rows. -/
theorem regular_window [Fintype X] {n : ℕ} {δ : ℚ} {W : X → Input (Coordinates H Y)}
    (trees : ColumnTrees s f) (pos : 0 < n) (reg : Regular W δ)
    (disc : (s : ℚ) ^ (2 * (k + 1) * k * r) * δ ≤ 1 / (2 * (n : ℚ)))
    (D : Finset H) (E : Finset Y) (a : Witness k (Word C) I) :
    Accurate n (fun x => (splitSeed E (unpack (W x))).1) (windowEvent k (entries f) C D E a) := by
  refine accurate_of_reads pos reg (separate E) _ (reading f D E a)
    (reading_small trees D E a) (reading_determines f D E a) ?_
  simpa only [Label, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_assoc] using disc

end Direct.Section.Mask
