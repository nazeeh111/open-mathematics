import Direct.SectionMaskDeterministic
import Direct.SectionMaskRejection

/-!
# The exterior comparison on the same deterministic words

For a rejected exterior component `E`, the comparison allows all remaining
exterior bits to vary. The two copies of the bits on `E` are overwritten
by the same block index. Discarding these two unused words gives the
exterior seed distribution in the conditioning argument.
-/

open Finset
open UniformBarrier (Input)
open Direct.Fit (Regular)
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Growth (Word Block Projection entries writeBits readBits)

variable {H Y I X : Type} {r s k n : ℕ}

/-- Here `Shared E` denotes the type of words outside `E`. The two words
of this type in the output are independent. -/
def exteriorSeed (E : Finset Y) : Input (Coordinates H Y) ≃
    ((Word H × Word H) × Shared E × Shared E) × (Word E × Word E) where
  toFun x :=
    let z := unpack x
    let a := (merge E).symm z.2.2.1
    let b := (merge E).symm z.2.2.2
    (((z.1, z.2.1), a.1, b.1), a.2, b.2)
  invFun := fun ⟨⟨⟨h, h'⟩, u, v⟩, c, d⟩ =>
    unpack.symm (h, h', merge E (u, c), merge E (v, d))
  left_inv := by
    intro x
    simp
  right_inv := by
    rintro ⟨⟨⟨h, h'⟩, u, v⟩, c, d⟩
    simp

def exteriorBlocks (f : I → Word H → Word Y → Fin r → Bool) (E : Finset Y)
    (h : Word H) (u : Shared E) (c : Word E) : Block I r :=
  entries f h (merge E (u, c))

def exteriorColumns (P : Word Y → Projection r) (E : Finset Y) (c : Word E) (u : Shared E) :
    Projection r :=
  P (merge E (u, c))

private def exteriorInput {E : Finset Y} (D : Finset H) (c : Word E)
    (side : Bool) (x : Input (Coordinates H Y)) : Input (H ⊕ Y) :=
  let z := (exteriorSeed E x).1
  Sum.elim (if side then overwrite D z.1.1 z.1.2 else z.1.1)
    (merge E ((if side then z.2.2 else z.2.1), c))

private theorem exterior_wiring {E : Finset Y} (D : Finset H) (c : Word E) (side : Bool) :
    Wiring (exteriorInput D c side) := by
  rintro (i | i)
  · right
    cases side with
    | false => exact ⟨.inl (.inl i), fun _ => rfl⟩
    | true =>
        by_cases hi : i ∈ D
        · refine ⟨.inl (.inr i), fun x => ?_⟩
          simp only [exteriorInput, Sum.elim_inl, if_true, overwrite, writeBits, readBits, dif_pos hi]
          rfl
        · refine ⟨.inl (.inl i), fun x => ?_⟩
          simp only [exteriorInput, Sum.elim_inl, if_true, overwrite, writeBits, dif_neg hi]
          rfl
  · by_cases hi : i ∈ E
    · exact .inl ⟨c ⟨i, hi⟩, fun _ => merge_fresh hi _ _⟩
    right
    cases side with
    | false => exact ⟨.inr (.inl i), fun _ => merge_shared hi _ _⟩
    | true => exact ⟨.inr (.inr i), fun _ => merge_shared hi _ _⟩

private def exteriorLabel (f : I → Word H → Word Y → Fin r → Bool)
    (D : Finset H) (E : Finset Y) (a : Witness k (Word E) I)
    (l : Label k r) (x : Input (Coordinates H Y)) : Bool :=
  let z := exteriorInput D (a l.2.1).1.1 l.1 x
  f ((a l.2.1).1.2 l.2.2.1) (z ∘ Sum.inl) (z ∘ Sum.inr) l.2.2.2

variable [Fintype H] [Fintype Y] {f : I → Word H → Word Y → Fin r → Bool}

private theorem exterior_determined (D : Finset H) (E : Finset Y) (a : Witness k (Word E) I)
    (x y : Input (Coordinates H Y))
    (agree : ∀ l, exteriorLabel f D E a l x = exteriorLabel f D E a l y) :
    (exteriorSeed E x).1 ∈ externalWindow k (exteriorBlocks f E) (overwrite D) a ↔
      (exteriorSeed E y).1 ∈ externalWindow k (exteriorBlocks f E) (overwrite D) a := by
  let block (z : Input (Coordinates H Y)) (side : Bool) (c : Word E) : Block I r :=
    let w := exteriorInput D c side z
    entries f (w ∘ Sum.inl) (w ∘ Sum.inr)
  have same (side : Bool) (i : Fin (k + 1)) (t : Fin k) :
      (block x side (a i).1.1).row ((a i).1.2 t) =
      (block y side (a i).1.1).row ((a i).1.2 t) := by
    funext j
    exact congrArg (fun b : Bool => if b then (1 : ℚ) else 0) (agree (side, i, t, j))
  simp only [externalWindow, mem_filter, mem_univ, true_and]
  change rowRank (window k (block x false) (block x true) a) = k + 1 ↔
    rowRank (window k (block y false) (block y true) a) = k + 1
  rw [window_congr a (same false) (same true)]

/-- Exactly the discrepancy used for the internal mask tests suffices for
the fixed windows of a rejected exterior component. -/
theorem regular_external [Fintype X] {W : X → Input (Coordinates H Y)}
    (trees : ColumnTrees s f) (hs : 0 < s) (pos : 0 < n) (hk : k ≤ r)
    (reg : Regular W (precision r s n))
    (D : Finset H) (E : Finset Y) (a : Witness k (Word E) I) :
    Accurate n (fun x => (exteriorSeed E (W x)).1)
      (externalWindow k (exteriorBlocks f E) (overwrite D) a) := by
  refine accurate_of_reads (s := s) pos reg (exteriorSeed E) _ (exteriorLabel f D E a) ?_
    (exterior_determined D E a) ?_
  · intro l
    exact (trees ((a l.2.1).1.2 l.2.2.1) l.2.2.2).wire
      (exterior_wiring D (a l.2.1).1.1 l.1)
  · simpa only [Label, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_assoc]
      using precision_le hk hs pos

end Direct.Section.Mask
