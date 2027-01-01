import Direct.RepeatLedgerCount
import Direct.RepeatLedgerTrace

/-!
# The dictionary cap for a search by single-bit extensions

The input is a set of distinct partial assignments. Each nonroot
assignment comes from a parent in the same set, by pinning one free
coordinate. For each used edge we assume the width bound and the three
true pivotal inequalities specified below. The proof constructs all
encodings from these edges. It does not require the arrival orders to
be consistent across faces or any prescribed ordering of the questions.

The last theorem applies these hypotheses directly to a Boolean target
tree. Establishing the inequalities from estimated statistics and proving
accuracy of the subsequent optimization are separate tasks.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Ledger

open Cut (Face pin)
variable {I : Type} [DecidableEq I] [Fintype I]
  {f : Input I → Bool} {D L m R : ℕ} {B : Finset I}

/-- A color fixes the final restriction to B and all outside answers.
The trace verifies the order and the actual prefixes. -/
structure Record (f : Input I → Bool) (D L : ℕ) {B : Finset I}
    {R : ℕ} (k : Color B R) (F : Face I) (w : Fin k.2.1.val → I)
    (G : Fin k.2.1.val → Face I) : Prop extends Trace f D L B F w G where
  inside : ∀ i : B, F i = k.1 i
  answers : ∀ h, F (w h) = some (k.2.2 h)

theorem Arrives.record {F : Face I} (arr : Arrives f D L F)
    (few : (mask F \ B).card ≤ R) :
    ∃ k : Color B R, ∃ (w : Fin k.2.1.val → I) (G : Fin k.2.1.val → Face I),
      Record f D L k F w G := by
  obtain ⟨t, w, G, a⟩ := arr.trace B
  have le : t ≤ R := a.count.le.trans few
  let k : Color B R := ⟨fun i => F i, ⟨⟨t, Nat.lt_succ_of_le le⟩, fun h => values F (w h)⟩⟩
  refine ⟨k, w, G, a, fun _ => rfl, ?_⟩
  intro h
  have set : F (w h) ≠ none := (a.names _ (a.outside h)).mpr ⟨h, rfl⟩
  change F (w h) = some ((F (w h)).getD false)
  cases e : F (w h) with
  | none => exact (set e).elim
  | some b => rfl

namespace Record
variable {k : Color B R} {F H : Face I} {w v : Fin k.2.1.val → I}
  {G P : Fin k.2.1.val → Face I}

/-- Same color and outside word determine the face, even if the
positions of the inside questions differ. -/
theorem unique (a : Record f D L k F w G) (b : Record f D L k H v P)
    (same : ∀ h, w h = v h) : F = H := by
  funext i
  by_cases hi : i ∈ B
  · exact (a.inside ⟨i, hi⟩).trans (b.inside ⟨i, hi⟩).symm
  by_cases set : F i ≠ none
  · obtain ⟨h, rfl⟩ := (a.names i hi).mp set
    rw [a.answers h, same h, b.answers h]
  have unset : H i = none := by
    by_contra nz
    obtain ⟨h, eq⟩ := (b.names i hi).mp nz
    exact set ((a.names i hi).mpr ⟨h, (same h).trans eq⟩)
  exact (not_not.mp set).trans unset.symm

theorem earlier_eq (a : Record f D L k F w G) (b : Record f D L k H v P)
    (h : Fin k.2.1.val) (same : ∀ u, u < h → w u = v u)
    (i : I) (out : i ∉ B) : G h i = P h i := by
  by_cases set : G h i ≠ none
  · obtain ⟨u, lt, rfl⟩ := (a.earlier h i out).mp set
    have known := (b.earlier h _ out).mpr ⟨u, lt, (same u lt).symm⟩
    rw [a.pins h _ set, b.pins h _ known, a.answers u, same u lt, b.answers u]
  have unset : P h i = none := by
    by_contra nz
    obtain ⟨u, lt, eq⟩ := (b.earlier h i out).mp nz
    exact set ((a.earlier h i out).mpr ⟨u, lt, (same u lt).trans eq⟩)
  exact (not_not.mp set).trans unset.symm

/-- The completed face is determined by the color and the earlier
outside names for every table argument x, including zero-weight x. -/
theorem same_stamp (a : Record f D L k F w G) (b : Record f D L k H v P)
    (h : Fin k.2.1.val) (same : ∀ u, u < h → w u = v u)
    (z : B → Bool) (x : Finset B) :
    stamp B (G h) z x = stamp B (P h) z x := by
  funext i
  by_cases hi : i ∈ B
  · simp [stamp, hi]
  simpa [stamp, hi] using a.earlier_eq b h same i hi

theorem shrink (a : Record f D L k F w G) (h u : Fin k.2.1.val) (le : h ≤ u) :
    freeSet B (G u) ⊆ freeSet B (G h) := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra set
  exact a.nested h u le i set (mem_filter.mp hi).2

theorem pattern (a : Record f D L k F w G) (h : Fin k.2.1.val)
    (i : B) (set : G h i ≠ none) : G h i = some ((k.1 i).getD false) := by
  have eq := (a.pins h i set).trans (a.inside i)
  rw [← eq]
  cases e : G h i with
  | none => exact (set e).elim
  | some b => rfl

end Record

/-- Construct the data required by the list count for a local family. -/
theorem encode (t : UniformBarrier.Tree I) (pos : 0 < D) (small : t.leaves ≤ 2^D)
    (U : Finset (Face I)) (B : Finset I)
    (arr : ∀ F ∈ U, Arrives t.run D L F)
    (few : ∀ F ∈ U, (mask F \ B).card ≤ R) : Encoded U B R L := by
  have assign (F : Face I) : ∃ k : Color B R, F ∈ U →
      ∃ (w : Fin k.2.1.val → I) (G : Fin k.2.1.val → Face I), Record t.run D L k F w G := by
    by_cases mem : F ∈ U
    · obtain ⟨k, data⟩ := (arr F mem).record (few F mem)
      exact ⟨k, fun _ => data⟩
    exact ⟨⟨fun _ => none, ⟨⟨0, Nat.succ_pos _⟩, Fin.elim0⟩⟩, fun h => (mem h).elim⟩
  let c F := Classical.choose (assign F)
  refine ⟨c, fun k => ?_⟩
  let X := U.filter fun F => c F = k
  have data (F : X) : ∃ (w : Fin k.2.1.val → I) (G : Fin k.2.1.val → Face I),
      Record t.run D L k F.val w G := by
    obtain ⟨mem, eq⟩ := mem_filter.mp F.property
    rw [← eq]
    exact Classical.choose_spec (assign F.val) mem
  let w (F : X) := Classical.choose (data F)
  let G (F : X) := Classical.choose (Classical.choose_spec (data F))
  have book (F : X) : Record t.run D L k F.val (w F) (G F) :=
    Classical.choose_spec (Classical.choose_spec (data F))
  let z (i : B) := (k.1 i).getD false
  refine ⟨w, fun F h => freeSet B (G F h),
    fun F h j x => score t.run D (stamp B (G F h) z x) j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F H same
    exact Subtype.ext ((book F).unique (book H) same)
  · intro F H h same
    funext j x
    exact congrArg (fun A => score t.run D A j) ((book F).same_stamp (book H) h same z x)
  · exact fun _ _ _ _ => score_nonneg _ _ _ _
  · exact fun _ _ _ => score_budget t pos small _
  · exact fun F => (book F).shrink
  intro F h
  rw [score_avg t.run D B (G F h) z (w F h) ((book F).outside h) ((book F).pattern h)]
  exact (book F).likely h

/-- The conditions used for one extension, expressed entirely in counts
of cube words. The conditional influence divided by D is at least 2^(-L).
The two other inequalities bound the unconditional mass and the fraction
of all pivotal words obeying the pins. -/
structure Admits (f : Input I → Bool) (m D L : ℕ) (F : Face I) (i : I) : Prop where
  fresh : F i = none
  width : (mask F).card ≤ D
  influence : Fintype.card (Input I) * D ≤ 2^L * (raw f F i * 2^(mask F).card)
  split : Fintype.card (Input I) ≤ raw f F i * 2^(3*D)
  popular : m+2 ≤ D → (Pivot.pivots f i).card ≤ raw f F i * 2^(m+2)

theorem Admits.likely {F : Face I} {i : I} (a : Admits f m D L F i)
    (pos : 0 < D) : Likely f D L F i := by
  have den : (0 : ℝ) < ((Fintype.card (Input I) * D : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos pos)
  unfold Likely score scaled
  rw [if_pos a.fresh, ← mul_div_assoc, le_div_iff₀ den, one_mul]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr a.influence

/-- No distinguished parent or global traversal order is required. -/
def Generated (f : Input I → Bool) (m D L : ℕ) (U : Finset (Face I)) : Prop :=
  ∀ F ∈ U, F = (fun _ => none) ∨
    ∃ G ∈ U, ∃ i b, Admits f m D L G i ∧ pin G i b = F

/-- Following predecessor edges backwards terminates since each edge
increases the number of pins by one. -/
theorem Generated.arrives {U : Finset (Face I)} (gen : Generated f m D L U)
    (pos : 0 < D) (F : Face I) (mem : F ∈ U) : Arrives f D L F := by
  generalize eq : (mask F).card = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rcases gen F mem with root | ⟨G, mg, i, b, edge, rfl⟩
    · rw [root]
      exact Arrives.root
    have fresh : i ∉ mask G := by simp [mask_mem, edge.fresh]
    rw [pin_mask, card_insert_of_not_mem fresh] at eq
    exact Arrives.step b (ih (mask G).card (by omega) G mg rfl)
      edge.fresh (edge.likely pos)

/-- Charge each child to the direction actually used for its insertion.
This gives the linear prefactor in the dimension n. -/
theorem state_bound (t : UniformBarrier.Tree I) (U : Finset (Face I))
    (pos : 0 < D) (small : t.leaves ≤ 2^D) (gen : Generated t.run m D L U) :
    U.card ≤ 1 + 2 * Fintype.card I * 2^(25*D + outside D m + 1 + 2 * outside D m * L) := by
  let S (i : I) := U.filter fun F => Admits t.run m D L F i
  have edge (i : I) (F : Face I) (mem : F ∈ S i) : Admits t.run m D L F i :=
    (mem_filter.mp mem).2
  refine dictionary_bound (m := m) (D := D) (L := L) t.run U (fun _ => none)
    pin S mask values ?_ (fun i F h => (edge i F h).width)
    (fun i F h => (edge i F h).split) (fun i le F h => (edge i F h).popular le) ?_
  · intro F mem
    rcases gen F mem with root | ⟨G, mg, i, b, a, eq⟩
    · exact Or.inl root
    exact Or.inr ⟨i, G, mem_filter.mpr ⟨mg, a⟩, b, eq⟩
  intro i B _
  apply encode t pos small
  · intro F h
    exact gen.arrives pos F (mem_filter.mp (mem_filter.mp h).1).1
  exact fun _ h => (mem_filter.mp h).2

/-- In particular, the dictionary never exceeds the stated quadratic
cap. All encodings, tables, chains and intermediate counts are derived. -/
theorem state_cap (t : UniformBarrier.Tree I) (U : Finset (Face I))
    (pos : 0 < D) (small : t.leaves ≤ 2^D) (gen : Generated t.run m D L U) :
    U.card ≤ 1 + 2 * (Fintype.card I)^2 *
      2^(27*D + outside D m + 1 + 2 * outside D m * L) :=
  (state_bound t U pos small gen).trans
    (weaken_cap _ _ _ _)

end Direct.Repetition.Ledger
