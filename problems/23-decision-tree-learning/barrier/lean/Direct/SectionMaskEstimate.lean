import Direct.SectionMaskCube
import Direct.SectionGrowthErrors

/-!
# Estimating the mask answer with short row witnesses

A draw distribution only needs to estimate each fixed window. The union
of the windows can be much more complicated. A positive test has a single
window of sufficient mass, and a negative test makes every window rare.
The final statement takes Boolean readings and counts column disagreements.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

section Estimate

variable {Ω X A : Type} [Fintype Ω] [Fintype X]

/-- Multiplicities of repeated draws are retained. -/
def observedCount (draw : X → Ω) (E : Finset Ω) : ℕ :=
  (univ.filter fun x => draw x ∈ E).card

/-- Absolute frequency error at most `1/(2n)`, after clearing denominators. -/
def Accurate (n : ℕ) (draw : X → Ω) (E : Finset Ω) : Prop :=
  2 * n * (Fintype.card Ω * observedCount draw E) ≤
    2 * n * (Fintype.card X * E.card) + Fintype.card Ω * Fintype.card X ∧
  2 * n * (Fintype.card X * E.card) ≤
    2 * n * (Fintype.card Ω * observedCount draw E) + Fintype.card Ω * Fintype.card X

variable [Nonempty Ω] [Nonempty X] {n : ℕ} {draw : X → Ω} {E : Finset Ω}

omit [Nonempty Ω] in
theorem Accurate.sound (acc : Accurate n draw E)
    (many : Fintype.card X ≤ n * observedCount draw E) :
    Fintype.card Ω ≤ 2 * n * E.card := by
  have lower : 2 * (Fintype.card Ω * Fintype.card X) ≤
      2 * n * (Fintype.card Ω * observedCount draw E) := by
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ many)).trans_eq ?_
    ac_rfl
  have key : Fintype.card Ω * Fintype.card X ≤ 2 * n * (Fintype.card X * E.card) := by
    have h := lower.trans acc.1
    omega
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := X))
  exact key.trans_eq (by ac_rfl)

omit [Nonempty X] in
theorem Accurate.complete (acc : Accurate n draw E)
    (many : 2 * Fintype.card Ω ≤ n * E.card) :
    Fintype.card X ≤ n * observedCount draw E := by
  have lower : 2 * (2 * (Fintype.card Ω * Fintype.card X)) ≤
      2 * n * (Fintype.card X * E.card) := by
    calc
      _ = 2 * Fintype.card X * (2 * Fintype.card Ω) := by ac_rfl
      _ ≤ 2 * Fintype.card X * (n * E.card) := Nat.mul_le_mul_left _ many
      _ = _ := by ac_rfl
  have key : 2 * (Fintype.card Ω * Fintype.card X) ≤
      2 * n * (Fintype.card Ω * observedCount draw E) := by
    have h := lower.trans acc.2
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2)
    (Fintype.card_pos (α := Ω)))
  rw [Nat.mul_assoc]
  exact key.trans_eq (by ac_rfl)

variable [Fintype A]

/-- The small-event estimates suffice for a union separated by a probability
gap. This uses the cardinality of the witness index, never independence. -/
private theorem estimate_iff_of_gap {events : A → Finset Ω} {b : ℕ} {p : Prop}
    (accurate : ∀ a, Accurate n draw (events a)) (room : 2 * b * Fintype.card A ≤ n)
    (sound : Fintype.card Ω ≤ 2 * n * (univ.biUnion events).card → p)
    (complete : p → Fintype.card Ω ≤ b * (univ.biUnion events).card) :
    (∃ a, Fintype.card X ≤ n * observedCount draw (events a)) ↔ p := by
  constructor
  · rintro ⟨a, many⟩
    have sub : events a ⊆ univ.biUnion events :=
      fun x hx => mem_biUnion.mpr ⟨a, mem_univ _, hx⟩
    exact sound (((accurate a).sound many).trans (Nat.mul_le_mul_left _ (card_le_card sub)))
  · intro yes
    have lower := complete yes
    have pos := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le lower)
    obtain ⟨_, hx⟩ := card_pos.mp pos
    obtain ⟨a, ha, _⟩ := mem_biUnion.mp hx
    obtain ⟨i, _, best⟩ := univ.exists_max_image (fun j => (events j).card) ⟨a, ha⟩
    have cover : (univ.biUnion events).card ≤ Fintype.card A * (events i).card := by
      calc
        _ ≤ ∑ j, (events j).card := card_biUnion_le
        _ ≤ ∑ _ : A, (events i).card := sum_le_sum best
        _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
    refine ⟨i, (accurate i).complete ?_⟩
    calc
      _ ≤ 2 * (b * (Fintype.card A * (events i).card)) :=
        Nat.mul_le_mul_left 2 (lower.trans (Nat.mul_le_mul_left _ cover))
      _ = 2 * b * Fintype.card A * (events i).card := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ room

end Estimate

open Growth (Word Block Projection height writeBits target entries wrongColumn)

variable {H Y I X : Type} {r : ℕ} [Fintype H] [Fintype Y]

abbrev Seeds (H : Type) (E : Finset Y) := Word H × Word H × Shared E × Word E × Word E

/-- One window of the observed comparison. Each side uses at most
`k (k + 1)` rows of the original readings, as shown by `window_congr`. -/
def windowEvent (k : ℕ) (M : Word H → Word Y → Block I r)
    (C D : Finset H) (E : Finset Y) (a : Witness k (Word C) I) : Finset (Seeds H E) :=
  univ.filter fun ⟨h, h', s, u, v⟩ =>
    rowRank (window k (fun c => M (writeBits C c h) (merge E (s, u)))
      (fun c => M (writeBits C c (overwrite D h h')) (merge E (s, v))) a) = k + 1

variable [Fintype I]

theorem windows_cover (k : ℕ) (M : Word H → Word Y → Block I r)
    (C D : Finset H) (E : Finset Y) :
    univ.biUnion (windowEvent k M C D E) =
      samples k (fun h s u => tuples k (fun c => M (writeBits C c h) (merge E (s, u))))
        (overwrite D) := by
  ext z
  obtain ⟨h, h', s, u, v⟩ := z
  simp only [mem_biUnion, mem_univ, true_and, windowEvent, mem_filter, samples]
  exact (test_iff_window k (fun c => M (writeBits C c h) (merge E (s, u)))
    (fun c => M (writeBits C c (overwrite D h h')) (merge E (s, v)))).symm

variable [Fintype X] [Nonempty X]

/-- The sampled test asks whether at least one window is frequent. -/
def sampled (k n : ℕ) (M : Word H → Word Y → Block I r)
    (C D : Finset H) (E : Finset Y) (draw : X → Seeds H E) : Prop :=
  ∃ a, Fintype.card X ≤ n * observedCount draw (windowEvent k M C D E a)

/-- Boolean readings, a bound on disagreement by trial column and accurate
fixed-window estimates imply the exact internal-mask answer. Neither the
factorization nor the ideal readings occur in the sampled test. -/
theorem sampled_iff {f g : I → Word H → Word Y → Fin r → Bool}
    {L : Word H → Block I r} {P : Word Y → Projection r}
    {C D : Finset H} {E : Finset Y} {w T n : ℕ} {draw : X → Seeds H E}
    (factor : ∀ h y, entries g h y = L h * P y)
    (noGrowth : height (Growth.stack L C) ≤ height L)
    (width : Fintype.card H ≤ w)
    (dense : Fintype.card (Word Y) ≤ 2 ^ T * (Growth.good P).card)
    (room : 2 * (2 * 2 ^ (2 * (w + T))) *
      (Fintype.card (Witness (height L) (Word C) I) + 1) ≤ n)
    (few : 2 * n * (2 * ∑ j, (wrongColumn f g j).card) < Fintype.card (Word Y))
    (accurate : ∀ a, Accurate n draw (windowEvent (height L) (entries f) C D E a)) :
    sampled (height L) n (entries f) C D E draw ↔
      Positive (height L) (shortBlocks L C) (overwrite (D ∩ target L)) := by
  let b := 2 * 2 ^ (2 * (w + T))
  have smaller : b ≤ 2 * n := by
    have h : 2 * b ≤ n :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans room
    omega
  have errors : 2 * n * (2 * (Growth.pairs fun h y =>
      entries f h y ≠ L h * P y).card) < Fintype.card (Word Y) := by
    simp only [← factor]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Growth.errors_le_columns f g))) few
  apply estimate_iff_of_gap (b := b) accurate
  · exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans room
  · rw [windows_cover]
    exact (answer_iff noGrowth width dense smaller errors D E).mp
  · rw [windows_cover]
    exact (answer_iff noGrowth width dense (le_refl b)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ smaller) errors) D E).mpr

end Direct.Section.Mask
