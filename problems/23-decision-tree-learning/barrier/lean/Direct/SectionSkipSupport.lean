import Direct.SectionSkipStep
import Direct.SectionDepthBlocks
import Direct.SectionSpliceSwitch

/-!
# Essential coordinates and the private-position invariant

A changing edge between two words can be found without altering any
coordinates on which they agree. We use this fact on both cubes.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

variable {I J : Type} [DecidableEq I] {F A : Face I} {i : I}
    {g : Input I → Bool} {G : J → Input I → Bool} {B : J → Finset I}

theorem pin_self (i : I) (x : Input I) : Splice.pin i (x i) x = x := by
  funext j
  by_cases h : j = i <;> simp [Splice.pin, h]

private theorem changing_aux (S : Finset I) (g : Input I → Bool) (x y : Input I)
    (diff : g x ≠ g y) (agree : ∀ i, i ∉ S → x i = y i) :
    ∃ i z, x i ≠ y i ∧ (∀ j, x j = y j → z j = x j) ∧ Splice.edge g i z = true := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    exact (diff (congrArg g (funext fun i => agree i (by simp)))).elim
  | @insert i S _ ih =>
    let w := Splice.pin i (y i) x
    have keep (j : I) (eq : x j = y j) : w j = x j := by
      by_cases e : j = i
      · subst j
        simp [w, Splice.pin, eq]
      simp [w, Splice.pin, e]
    by_cases eq : g x = g w
    · have tail (j : I) (out : j ∉ S) : w j = y j := by
        by_cases e : j = i
        · simp [w, Splice.pin, e]
        simpa [w, Splice.pin, e] using agree j (by simp [e, out])
      obtain ⟨j, z, changed, old, edge⟩ :=
        ih w (fun h => diff (eq.trans h)) tail
      exact ⟨j, z, fun a => changed ((keep j a).trans a),
        fun k a => (old k ((keep k a).trans a)).trans (keep k a), edge⟩
    refine ⟨i, x, ?_, fun _ _ => rfl, Splice.edge_iff.mpr ?_⟩
    · intro same
      have self : w = x := by unfold w; rw [← same, pin_self]
      exact eq (congrArg g self.symm)
    intro h
    have both (v : Bool) : g (Splice.pin i v x) = g (Splice.pin i false x) := by
      cases v
      · rfl
      · exact h.symm
    have bad := (both (x i)).trans (both (y i)).symm
    rw [pin_self] at bad
    exact eq bad

/-- Essential positions of the restricted function, dropping all pins. -/
def support [Fintype I] (g : Input I → Bool) : Finset I :=
  univ.filter (Splice.Essential g)

def Varies (g : Input I → Bool) : Prop := ∃ x y, g x ≠ g y

/-- A gate which is still nonconstant has all private coordinates free. -/
def Untouched (B : J → Finset I) (G : J → Input I → Bool) (F : Face I) : Prop :=
  ∀ j, Varies (rest (G j) F) → ∀ i, Depth.exclusive B j i → F i = none

omit [DecidableEq I] in
theorem untouched_blank (B : J → Finset I) (G : J → Input I → Bool) :
    Untouched B G blank := fun _ _ _ _ => rfl

omit [DecidableEq I] in
theorem rest_under (g : Input I → Bool) (u : Under F A) (x : Input I) :
    rest g F (write A x) = rest g A x := by
  apply congrArg g
  funext i
  cases h : F i with
  | none => simp [write, h]
  | some b => simp [write, h, u i b h]

omit [DecidableEq I] in
theorem Varies.under (h : Varies (rest g A)) (u : Under F A) : Varies (rest g F) := by
  obtain ⟨x, y, diff⟩ := h
  exact ⟨write A x, write A y, by simpa only [rest_under g u] using diff⟩

variable [Fintype I]

theorem changing (g : Input I → Bool) {x y : Input I} (diff : g x ≠ g y) :
    ∃ i z, x i ≠ y i ∧ (∀ j, x j = y j → z j = x j) ∧ Splice.edge g i z = true :=
  changing_aux univ g x y diff (fun i h => (h (mem_univ i)).elim)

theorem mem_support : i ∈ support g ↔ Splice.Essential g i := by
  simp [support]

theorem support_agree {x y : Input I} (eq : Agrees (support g) x y) : g x = g y := by
  by_contra diff
  obtain ⟨i, z, changed, _, edge⟩ := changing g diff
  exact changed (eq i (mem_support.mpr ⟨z, edge⟩))

theorem support_free (h : i ∈ support (rest g F)) : F i = none := by
  obtain ⟨x, edge⟩ := mem_support.mp h
  cases a : F i with
  | none => rfl
  | some b =>
    exfalso
    apply Splice.edge_iff.mp edge
    apply congrArg g
    funext j
    by_cases e : j = i <;> simp [write, Splice.pin, e, a]

theorem Uses.support (uses : Uses B G) (F : Face I) (j : J) :
    support (rest (G j) F) ⊆ B j := by
  intro i hi
  obtain ⟨x, edge⟩ := mem_support.mp hi
  by_contra out
  apply Splice.edge_iff.mp edge
  apply uses j
  intro k hk
  have ne : k ≠ i := by rintro rfl; exact out hk
  simp [write, Splice.pin, ne]

/-- Reading the essential support makes a gate constant on every
resulting face. -/
theorem fixed_support {R : Finset I} (free : ∀ i ∈ R, F i = none)
    (cover : support (rest g F) ⊆ R) (w : Input I) :
    ¬ Varies (rest g (assign F R w)) := by
  rintro ⟨x, y, diff⟩
  apply diff
  rw [← rest_under g (assign_under free w), ← rest_under g (assign_under free w) y]
  apply support_agree
  intro i hi
  simp [write, assign, cover hi]

end Direct.Section.Skip
