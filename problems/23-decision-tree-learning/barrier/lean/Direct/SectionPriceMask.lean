import Direct.SectionSpliceActivity

/-!
# Masks for an unknown exterior restriction

The first copy of each bit says whether to overwrite. The second gives the
new value. Requiring a specific overwrite on `A` and freedom on `B` uses
at most `2 * A.card + B.card` fixed mask bits. If a switch survives with
positive activity, each of its essential inputs stays essential.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Prune
namespace Direct.Section.Price

variable {I : Type} {f : Event I} {w x : Input I} {z : Input (I ⊕ I)}

def applyMask (z : Input (I ⊕ I)) (x : Input I) : Input I :=
  fun i => if z (.inl i) then z (.inr i) else x i

def masked (f : Event I) (z : Input (I ⊕ I)) : Event I := fun x => f (applyMask z x)

theorem masked_mono (up : Monotone f) (z : Input (I ⊕ I)) : Monotone (masked f z) := by
  intro x y h
  apply up
  intro i
  by_cases flag : z (.inl i) = true
  · simp [applyMask, flag]
  · simpa [applyMask, flag] using h i

variable [DecidableEq I] {A B : Finset I}

def coordinates (A B : Finset I) : Finset (I ⊕ I) :=
  (A ∪ B).image Sum.inl ∪ A.image Sum.inr

def desired (A : Finset I) (w : Input I) : Input (I ⊕ I) :=
  Sum.elim (fun i => decide (i ∈ A)) w

theorem coordinates_le {ℓ b : ℕ} (pins : A.card ≤ ℓ) (size : B.card ≤ b) :
    (coordinates A B).card ≤ 2 * ℓ + b := by
  have h := (card_union_le ((A ∪ B).image (Sum.inl : I → I ⊕ I)) (A.image Sum.inr)).trans
    (Nat.add_le_add (card_image_le.trans (card_union_le A B)) card_image_le)
  unfold coordinates
  omega

variable [Fintype I]

def required (A B : Finset I) (w : Input I) : Finset (Input (I ⊕ I)) :=
  univ.filter fun z => ∀ i ∈ coordinates A B, z i = desired A w i

theorem mem_required :
    z ∈ required A B w ↔ Agrees (coordinates A B) z (desired A w) := by
  simp only [required, mem_filter, mem_univ, true_and, Agrees]

theorem required_cell (A B : Finset I) (w : Input I) :
    Cell (required A B w) (coordinates A B) := by
  intro x hx y
  rw [mem_required]
  have eq := mem_required.mp hx
  exact ⟨fun h i hi => (h i hi).trans (eq i hi).symm,
    fun h i hi => (h i hi).trans (eq i hi)⟩

theorem required_card (A B : Finset I) (w : Input I) :
    (required A B w).card * 2 ^ (coordinates A B).card = Fintype.card (Input (I ⊕ I)) := by
  apply le_antisymm (pinned_bound _ _ (desired A w) fun _ h => mem_required.mp h)
  rw [← card_univ]
  refine refill_bound _ _ _ (desired A w) ?_
  exact fun _ _ => mem_required.mpr fun i hi => by simp [UniformBarrier.overwrite, hi]

theorem forced_bits (req : z ∈ required A B w) {i : I} (hi : i ∈ A) :
    z (.inl i) = true ∧ z (.inr i) = w i := by
  have eq := mem_required.mp req
  have flag := eq (.inl i) (mem_union_left _ (mem_image_of_mem _ (mem_union_left _ hi)))
  exact ⟨by simpa [desired, hi] using flag, eq _ (mem_union_right _ (mem_image_of_mem _ hi))⟩

theorem free_bits (disj : Disjoint A B) (req : z ∈ required A B w) {i : I} (hi : i ∈ B) :
    z (.inl i) = false := by
  have no : i ∉ A := fun h => disjoint_left.mp disj h hi
  have flag := mem_required.mp req (.inl i)
    (mem_union_left _ (mem_image_of_mem _ (mem_union_right _ hi)))
  simpa [desired, no] using flag

/-- On a required mask all the remaining changes are exterior to the switch. -/
theorem masked_splice (disj : Disjoint A B) (req : z ∈ required A B w) (x u : Input I) :
    applyMask z (splice B u x) = splice A w (splice B u (applyMask z x)) := by
  funext i
  by_cases hi : i ∈ A
  · obtain ⟨flag, value⟩ := forced_bits req hi
    simp [applyMask, splice, flag, value, hi]
  by_cases hb : i ∈ B
  · simp [applyMask, splice, free_bits disj req hb, hi, hb]
  simp [applyMask, splice, hi, hb]

theorem masked_active (disj : Disjoint A B) (req : z ∈ required A B w) :
    Active (masked f z) B x ↔ Active (fun y => f (splice A w y)) B (applyMask z x) := by
  simp only [Active, masked, masked_splice disj req]

theorem masked_switch (disj : Disjoint A B) (req : z ∈ required A B w)
    (sw : Switch (fun y => f (splice A w y)) B) : Switch (masked f z) B := by
  intro x y hx hy u
  simp only [masked, masked_splice disj req]
  exact sw _ _ ((masked_active disj req).mp hx) ((masked_active disj req).mp hy) u

theorem masked_essential (disj : Disjoint A B) (req : z ∈ required A B w)
    (sw : Switch (fun y => f (splice A w y)) B)
    (used : ∀ i ∈ B, Essential (fun y => f (splice A w y)) i)
    (pos : 0 < activity (masked f z) B) : ∀ i ∈ B, Essential (masked f z) i := by
  have someActive : 0 < (contexts (masked f z) B).card := by
    by_contra none
    simp [activity, Nat.eq_zero_of_not_pos none] at pos
  obtain ⟨y, hy⟩ := card_pos.mp someActive
  have ay := (masked_active disj req).mp (mem_contexts.mp hy)
  intro i hi
  obtain ⟨v, hv⟩ := used i hi
  have av := active_of_edge hi hv
  refine ⟨splice B v y, edge_iff.mpr ?_⟩
  have same (b : Bool) :
      masked f z (Splice.pin i b (splice B v y)) = f (splice A w (Splice.pin i b v)) := by
    have eq : Splice.pin i b (splice B v y) = splice B (Splice.pin i b v) y := by
      funext j
      by_cases e : j = i <;> simp [Splice.pin, splice, e, hi]
    rw [eq, masked, masked_splice disj req]
    exact (sw.label ((pin_active_iff hi b).mpr av) ay).symm
  rw [same, same]
  exact edge_iff.mp hv

end Direct.Section.Price
