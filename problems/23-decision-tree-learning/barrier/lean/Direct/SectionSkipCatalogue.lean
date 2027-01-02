import Direct.SectionSkipRecord
import Direct.SectionSpliceActivity

/-!
# Finding an observed support for each influential position

A catalog may list additional sets. The condition on it only requires
recovery of genuine private switches on each actual face after a bounded
number of unknown exterior pins. The proof below supplies such a switch
from a single high actual influence. It does not ask the catalog to
identify the gate or the values of the pins.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune Repetition.Pivot

variable {I J : Type} [DecidableEq I] [Fintype I] {F : Face I}
    {f : Input I → Bool} {b ℓ Δ : ℕ} {θ τ : ℚ} {i : I}

def VisibleSwitch (f : Input I → Bool) (D : Finset I) (b : ℕ) (τ : ℚ) : Prop :=
  D.Nonempty ∧ D.card ≤ b ∧ Splice.Switch f D ∧
    (∀ i ∈ D, Splice.Essential f i) ∧ τ ≤ Splice.activity f D

def Catalogues (data : Face I → List (Finset I)) (f : Input I → Bool)
    (b ℓ : ℕ) (τ : ℚ) : Prop :=
  ∀ F A w D, Disjoint A D → A.card ≤ ℓ →
    VisibleSwitch (fun x => rest f F (Splice.splice A w x)) D b τ → D ∈ data F

def recordRate (Δ : ℕ) (θ : ℚ) : ℚ := θ / (((Δ+1)*2^Δ : ℕ) : ℚ)

omit [DecidableEq I] [Fintype I] in
theorem recordRate_pos (pos : 0 < θ) (Δ : ℕ) : 0 < recordRate Δ θ :=
  div_pos pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))))

theorem influence_rate (f : Input I → Bool) (F : Face I) (i : I) :
    influence f F i = ((pivots (rest f F) i).card : ℚ) / Fintype.card (Input I) := by
  rw [influence, dist_card]
  rfl

theorem high_pivots (pos : 0 < θ) (high : θ ≤ influence f F i) :
    (pivots (rest f F) i).Nonempty := by
  rw [influence_rate] at high
  by_contra empty
  rw [not_nonempty_iff_eq_empty.mp empty, card_empty, Nat.cast_zero, zero_div] at high
  exact not_le_of_gt pos high

theorem record_mass {C : Finset (Input I)} (high : θ ≤ influence f F i)
    (charge : (pivots (rest f F) i).card ≤ ((Δ+1)*2^Δ) * C.card) :
    recordRate Δ θ ≤ (C.card : ℚ) / Fintype.card (Input I) := by
  have pos : 0 < (((Δ+1)*2^Δ : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  rw [recordRate, div_le_iff₀ pos, mul_comm, ← mul_div_assoc, ← Nat.cast_mul]
  rw [influence_rate] at high
  exact high.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr charge) (volume_pos I).le)

variable [DecidableEq J] [Fintype J] {B : J → Finset I} {G : J → Input I → Bool}
    {H : Input J → Bool} {h j : J} {data : Face I → List (Finset I)}

omit [Fintype I] in
theorem impose_eq (good : Untouched B G F) (f : Input I → Bool) (j : J) (p : Finset J) :
    rest f (impose B G F j p) =
      fun x => rest f F (Splice.splice (forced B G F j) (command B p) x) := by
  funext x
  apply congrArg f
  funext i
  by_cases mem : i ∈ forced B G F j
  · simp [write, impose, assign, Splice.splice, mem, forced_free good j i mem]
  simp [write, impose, assign, Splice.splice, mem]

/-- At least one neighboring gate that uses the position becomes
a visible private switch after at most Δ times b exterior pins. -/
theorem visible_neighbor (uses : Uses B G) (force : Forces B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H) (good : Untouched B G F)
    (pos : 0 < θ) (mem : i ∈ B h) (high : θ ≤ influence f F i) :
    ∃ j ∈ insert h (neighbors B h), i ∈ support (rest (G j) F) ∧
      ∃ A w, Disjoint A (B j) ∧ A.card ≤ Δ*b ∧ (∀ k ∈ A, F k = none) ∧
        VisibleSwitch (fun x => rest f F (Splice.splice A w x))
          (support (rest (G j) F)) b (recordRate Δ θ) := by
  obtain ⟨j, near, p, _, ⟨x, hx⟩, charge⟩ :=
    record_bound uses force good comp up degree mem (high_pivots pos high)
  obtain ⟨inside, active⟩ := mem_witnesses.mp hx
  have outside : Disjoint (forced B G F j) (B j) :=
    disjoint_left.mpr fun _ a c => forced_out (not_neighbor B j) c a
  refine ⟨j, near, inside, forced B G F j, command B p, outside,
    forced_size width (degree j), forced_free good j, ?_⟩
  rw [← impose_eq good f j p]
  refine ⟨⟨i, inside⟩, (card_le_card (uses.support F j)).trans (width j),
    imposed_switch uses force good comp up j p,
    imposed_essential uses force good comp up j p x active, record_mass high ?_⟩
  exact charge.trans (Nat.mul_le_mul_left _ (card_le_card fun _ h =>
    Splice.mem_contexts.mpr (mem_witnesses.mp h).2))

theorem Catalogues.neighbor (lists : Catalogues data f b (Δ*b) (recordRate Δ θ))
    (uses : Uses B G) (force : Forces B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H) (good : Untouched B G F)
    (pos : 0 < θ) (mem : i ∈ B h) (high : θ ≤ influence f F i) :
    ∃ j ∈ insert h (neighbors B h),
      i ∈ support (rest (G j) F) ∧ support (rest (G j) F) ∈ data F := by
  obtain ⟨j, near, inside, A, w, disj, pins, _, switch⟩ :=
    visible_neighbor uses force width degree comp up good pos mem high
  exact ⟨j, near, inside, lists F A w _ (disj.mono_right (uses.support F j)) pins switch⟩

end Direct.Section.Skip
