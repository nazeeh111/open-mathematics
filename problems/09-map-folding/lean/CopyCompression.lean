import Std

/-!
Gap compression for comparison keys on at most four physical blocks.
A set with fewer than four blocks can be padded with repeated indices.
This file checks the arithmetic of compression independently of any
particular mountain–valley assignment or finite stack census.
-/

namespace MapFolding.CopyCompression

/-- Four weakly increasing block indices, described by their successive gaps. -/
structure Blocks where
  base : Nat
  gap₁ : Nat
  gap₂ : Nat
  gap₃ : Nat

def Blocks.index (b : Blocks) (i : Fin 4) : Nat :=
  b.base + (if i.val ≥ 1 then b.gap₁ else 0) +
    (if i.val ≥ 2 then b.gap₂ else 0) + (if i.val ≥ 3 then b.gap₃ else 0)

def Blocks.compressed (b : Blocks) : Blocks :=
  ⟨0, min b.gap₁ 2, min b.gap₂ 2, min b.gap₃ 2⟩

private theorem fin4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have bound := i.isLt
  simp only [Fin.ext_iff]
  change i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3
  omega

/-- Arbitrary sampled indices are covered, including repeats for padding. -/
theorem represent_sample (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ blocks : Blocks, blocks.index 0 = a ∧ blocks.index 1 = b ∧
      blocks.index 2 = c ∧ blocks.index 3 = d := by
  refine ⟨⟨a, b-a, c-b, d-c⟩, ?_⟩
  simp [Blocks.index, show (3 : Fin 4).val = 3 by decide]
  omega

/-- Every retained block index fits amongst the first seven blocks. -/
theorem compressed_index_le_six (b : Blocks) (i : Fin 4) :
    b.compressed.index i ≤ 6 := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;>
    simp [Blocks.index, Blocks.compressed, show (3 : Fin 4).val = 3 by decide] <;> omega

/-- Capping individual gaps at two preserves strict comparisons of keys whose
index correction is zero or one. Corrections may differ at the two endpoints. -/
theorem shifted_lt_iff (b : Blocks) (i j : Fin 4) (u v : Fin 2) :
    b.compressed.index i + u.val < b.compressed.index j + v.val ↔
    b.index i + u.val < b.index j + v.val := by
  have hu := u.isLt
  have hv := v.isLt
  rcases fin4 i with rfl | rfl | rfl | rfl <;>
    rcases fin4 j with rfl | rfl | rfl | rfl <;>
    simp [Blocks.index, Blocks.compressed, show (3 : Fin 4).val = 3 by decide] <;> omega

theorem shifted_eq_iff (b : Blocks) (i j : Fin 4) (u v : Fin 2) :
    b.compressed.index i + u.val = b.compressed.index j + v.val ↔
    b.index i + u.val = b.index j + v.val := by
  have lr := shifted_lt_iff b i j u v
  have rl := shifted_lt_iff b j i v u
  omega

structure Key where
  band : Nat
  block : Fin 4
  offset : Fin 2
  slot : Nat

private def signed (reverse : Nat → Bool) (band n : Nat) : Int :=
  if reverse band then -(n : Int) else (n : Int)

def Below (reverse : Nat → Bool) (blocks : Blocks) (a b : Key) : Prop :=
  let x := signed reverse a.band (blocks.index a.block + a.offset.val)
  let y := signed reverse b.band (blocks.index b.block + b.offset.val)
  a.band < b.band ∨ (a.band = b.band ∧ (x < y ∨ (x = y ∧ a.slot < b.slot)))

/-- Compression preserves the full comparison of two layer keys. The sign
depends only on the band, and the slot breaks exactly the original ties. -/
theorem below_compressed_iff (reverse : Nat → Bool) (blocks : Blocks) (a b : Key) :
    Below reverse blocks.compressed a b ↔ Below reverse blocks a b := by
  by_cases band : a.band = b.band
  · have lt := shifted_lt_iff blocks a.block b.block a.offset b.offset
    have gt := shifted_lt_iff blocks b.block a.block b.offset a.offset
    have eq := shifted_eq_iff blocks a.block b.block a.offset b.offset
    cases h : reverse b.band <;>
      simp only [Below, signed, band, h, Bool.false_eq_true, true_and, if_false, if_true,
        Nat.lt_irrefl, false_or, Int.ofNat_lt, Int.ofNat_inj, Int.neg_lt_neg_iff,
        Int.neg_inj] <;> omega
  · simp [Below, band]

/-- Every shifted coordinate fits in eight positions, even when the
rightmost retained block has correction one. -/
theorem shifted_index_lt_eight (b : Blocks) (i : Fin 4) (offset : Fin 2) :
    b.compressed.index i + offset.val < 8 := by
  have bound := compressed_index_le_six b i
  have correction := offset.isLt
  omega

def Alternates (reverse : Nat → Bool) (blocks : Blocks) (a b c d : Key) : Prop :=
  (Below reverse blocks a c ∧ Below reverse blocks c b ∧ Below reverse blocks b d) ∨
    (Below reverse blocks c a ∧ Below reverse blocks a d ∧ Below reverse blocks d b)

/-- Any violation involving two oriented hinges survives the compression. -/
theorem alternates_compressed_iff (reverse : Nat → Bool) (blocks : Blocks) (a b c d : Key) :
    Alternates reverse blocks.compressed a b c d ↔ Alternates reverse blocks a b c d := by
  simp only [Alternates, below_compressed_iff]

end MapFolding.CopyCompression
