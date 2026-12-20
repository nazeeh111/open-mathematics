import Direct.AnchorReach

/-! Coordinates used by a tree and projection of a certificate onto one child. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
abbrev DT := UniformBarrier.Tree
variable {I : Type} [DecidableEq I]

def footprint : DT I → Finset I
  | .leaf _ => ∅
  | .ask i l r => insert i (footprint l ∪ footprint r)

def privateBits : DT I → Prop
  | .leaf _ => True
  | .ask i l r => i ∉ footprint l ∧ i ∉ footprint r ∧ Disjoint (footprint l) (footprint r) ∧
      privateBits l ∧ privateBits r

def canFail (t : DT I) := ∃ x, t.run x = false

def zeros : DT I → Prop
  | .leaf _ => True
  | .ask _ l r => zeros l ∧ zeros r ∧
     ((∃ x, l.run x = true) → canFail r) ∧ ((∃ x, r.run x = true) → canFail l)

def orient (i : I) (b : Bool) (l r : DT I) : DT I :=
  if b then .ask i r l else .ask i l r

theorem orient_space (i : I) (b : Bool) (l r : DT I) :
    footprint (orient i b l r) = insert i (footprint l ∪ footprint r) := by
  cases b <;> simp [orient,footprint,union_comm]

omit [DecidableEq I] in
theorem orient_run (i : I) (b : Bool) (l r : DT I) (x : Input I) :
    (orient i b l r).run x = if x i = b then l.run x else r.run x := by
  cases b <;> cases h : x i <;> simp [orient,UniformBarrier.Tree.run,h]

theorem tested_sub (t : DT I) (x : Input I) : t.tested x ⊆ footprint t := by
  induction t with
  | leaf b => simp [footprint,UniformBarrier.Tree.tested]
  | ask i l r hl hr =>
    rw [UniformBarrier.Tree.tested,footprint]
    apply insert_subset_insert
    cases x i
    · exact hl.trans subset_union_left
    exact hr.trans subset_union_right

theorem local_run {t : DT I} {x y : Input I} (eq : Agrees (footprint t) x y) :
    t.run x = t.run y :=
  (follow t y x fun j h => eq j (tested_sub _ _ h)).1

def cert (t : DT I) (C : Finset I) (x : Input I) : Prop :=
  ∀ y, Agrees C y x → t.run y = true

theorem project {i : I} {b : Bool} {l r : DT I} {C : Finset I} {x : Input I}
    (ok : cert (orient i b l r) C x) (bit : x i = b) (clean : i ∉ footprint l) :
    cert l (C ∩ footprint l) x := by
  intro z hz
  let y := fun j => if j ∈ footprint l then z j else x j
  have eq : Agrees C y x := by
    intro j hj
    by_cases h : j ∈ footprint l
    · simp [y,h,hz j (mem_inter.mpr ⟨hj,h⟩)]
    simp [y,h]
  have same : l.run z = l.run y :=
    local_run fun j hj => by simp [y,hj]
  have hy : y i = b := by simp [y,clean,bit]
  rw [same]
  simpa [orient_run,hy] using ok y eq

theorem must_block {i : I} {b : Bool} {l r : DT I} {C : Finset I} {x : Input I}
    (ok : cert (orient i b l r) C x) (other : canFail r) (clean : i ∉ footprint r) :
    ∃ j ∈ C, j = i ∨ j ∈ footprint r := by
  by_contra! none
  obtain ⟨z,hz⟩ := other
  let y := fun j => if j = i then !b else if j ∈ footprint r then z j else x j
  have eq : Agrees C y x := by
    intro j hj
    have h := none j hj
    simp [y,h.1,h.2]
  have same : r.run y = r.run z := local_run fun j hj => by
    have ne : j ≠ i := fun e => clean (e ▸ hj)
    simp [y,ne,hj]
  have hy : y i ≠ b := by simp [y]
  simpa [orient_run,hy,same,hz] using ok y eq

end Hunt

end Direct.Anchor
