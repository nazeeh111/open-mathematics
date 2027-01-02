import Direct.SectionSpliceSupport

/-!
# Private switches

The only structural hypothesis is that all nonconstant sections on
the hidden set are the same function. An essential anchor makes its
changing-edge event nonempty. Its internal factor ignores the anchor
itself. After a successful overwrite, changing edges with both endpoints
in the recovered active set identify precisely the essential switch bits.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I : Type} [DecidableEq I] {f K : Event I} {B : Finset I}
    {w x y : Input I} {i j : I}

def Active (f : Event I) (B : Finset I) (x : Input I) : Prop :=
  ∃ u v, f (splice B u x) ≠ f (splice B v x)

def Switch (f : Event I) (B : Finset I) : Prop :=
  ∀ x y, Active f B x → Active f B y → ∀ u, f (splice B u x) = f (splice B u y)

theorem active_iff (same : ∀ j, j ∉ B → x j = y j) : Active f B x ↔ Active f B y := by
  have e (u : Input I) : splice B u x = splice B u y := by
    funext j
    by_cases hj : j ∈ B
    · simp [splice, hj]
    · simp [splice, hj, same j hj]
  simp only [Active, e]

theorem pin_active_iff (hi : i ∈ B) (b : Bool) :
    Active f B (pin i b x) ↔ Active f B x := by
  apply active_iff
  intro j hj
  simp [pin, show j ≠ i from fun e => hj (e.symm ▸ hi)]

theorem active_of_edge (hi : i ∈ B) (yes : edge f i x = true) : Active f B x := by
  have e (b : Bool) : splice B (pin i b x) x = pin i b x := by
    funext j
    by_cases hj : j ∈ B
    · simp [splice, hj]
    · simp [splice, pin, hj, show j ≠ i from fun e => hj (e.symm ▸ hi)]
  exact ⟨pin i false x, pin i true x, by rw [e, e]; exact edge_iff.mp yes⟩

theorem Switch.label (h : Switch f B) (hx : Active f B x) (hw : Active f B w) :
    f x = f (splice B x w) := by
  have e : splice B x x = x := by funext j; simp [splice]
  simpa only [e] using h x w hx hw x

/-- The reference word is needed only to exhibit the internal predicate. -/
theorem Switch.split (h : Switch f B) (hi : i ∈ B) (hw : edge f i w = true) :
    Split (edge f i) (B.erase i)
      (edge (fun z => f (splice B z w)) i) (Active f B) := by
  constructor
  · intro u v eq
    have e (b : Bool) : splice B (pin i b u) w = splice B (pin i b v) w := by
      funext j
      by_cases hj : j ∈ B
      · by_cases ne : j = i
        · simp [splice, pin, ne]
        · simp [splice, pin, hj, ne, eq j (mem_erase.mpr ⟨ne, hj⟩)]
      · simp [splice, hj]
    simp only [edge, e]
  · intro u v eq
    exact active_iff fun j hj => eq j (fun m => hj (mem_erase.mp m).2)
  intro u
  have aw := active_of_edge hi hw
  have compare (hu : Active f B u) :
      edge f i u = edge (fun z => f (splice B z w)) i u := by
    have e (b : Bool) := h.label ((pin_active_iff hi b).mpr hu) aw
    exact congrArg₂ Bool.xor (e false) (e true)
  constructor
  · intro yes
    have a := active_of_edge hi yes
    exact ⟨(compare a).symm.trans yes, a⟩
  · rintro ⟨yes, a⟩
    exact (compare a).trans yes

/-- A single observation tests the target on the endpoints and the
recovered predicate on the same two endpoints. -/
def observed (f K : Event I) (j : I) : Event I :=
  fun x => edge f j x && K (pin j false x) && K (pin j true x)

theorem Switch.observed_iff (h : Switch f B) (used : ∀ j ∈ B, Essential f j)
    (correct : ∀ z, K z = true ↔ Active f B z) (j : I) :
    (∃ x, observed f K j x = true) ↔ j ∈ B := by
  simp only [observed, Bool.and_eq_true, correct]
  constructor
  · rintro ⟨z, ⟨diff, low⟩, high⟩
    by_contra out
    have e : splice B (pin j false z) (pin j true z) = pin j true z := by
      funext k
      by_cases hk : k ∈ B
      · simp [splice, pin, hk, show k ≠ j from fun t => out (t ▸ hk)]
      · simp [splice, hk]
    exact edge_iff.mp diff (by simpa only [e] using h.label low high)
  intro hj
  obtain ⟨z, yes⟩ := used j hj
  have active := active_of_edge hj yes
  exact ⟨z, ⟨yes, (pin_active_iff hj false).mpr active⟩,
    (pin_active_iff hj true).mpr active⟩

variable [Fintype I] {P : I → Finset I}

theorem Switch.recover (h : Switch f B) (hi : i ∈ B) (used : ∀ j ∈ B, Essential f j)
    (fac : Factors (edge f i) P) :
    ∃ S ⊆ retained (edge f i) P, S.biUnion id ⊆ B.erase i ∧
      ∀ w, edge f i w = true →
        let K := fun x => edge f i (splice (S.biUnion id) w x)
        (∀ x, K x = true ↔ Active f B x) ∧
        ∀ j, (∃ x, observed f K j x = true) ↔ j ∈ B := by
  obtain ⟨z, yes⟩ := used i hi
  obtain ⟨S, sub, inside, ok⟩ := fac.recover (h.split hi yes)
  exact ⟨S, sub, inside, fun w hw => ⟨ok w hw, h.observed_iff used (ok w hw)⟩⟩

end Direct.Section.Splice
