import Direct.SectionSkipPins

/-!
# A private switch after prescribing the neighboring outputs

In any exterior context, the resulting section of the target factors
through a monotone Boolean function of the one remaining gate. If
that section is active, this last function must be the identity.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

variable {I J : Type} {G : J → Input I → Bool} {B : J → Finset I}
    {F : Face I} {j k : J} {H : Input J → Bool} {f : Input I → Bool}

/-- Evaluations of all the actual gates at the same raw word. -/
def gates (G : J → Input I → Bool) (F : Face I) (x : Input I) : Input J :=
  fun j => rest (G j) F x

theorem monotone_bit {h : Bool → Bool} (inc : Monotone h) (diff : h false ≠ h true) :
    ∀ v, h v = v := by
  have a : h false = false ∧ h true = true :=
    (show ∀ x y : Bool, x ≤ y → x ≠ y → x = false ∧ y = true by decide)
      _ _ (inc (by decide)) diff
  intro v
  cases v
  · exact a.1
  · exact a.2

theorem monotone_choice {h : Bool → Bool} (inc : Monotone h) {a b : Bool}
    (diff : h a ≠ h b) : ∀ v, h v = v := by
  apply monotone_bit inc
  intro eq
  apply diff
  cases a <;> cases b <;> simp [eq]

section
variable [DecidableEq I]

theorem essential_of_section {x : Input I} {D : Finset I} {g : Input I → Bool}
    (same : ∀ u, f (Splice.splice D u x) = g u) {i : I} (used : Splice.Essential g i) :
    Splice.Essential f i := by
  obtain ⟨a, b, yes, no, agree⟩ := Splice.essential_iff.mp used
  apply Splice.essential_iff.mpr
  refine ⟨_, _, (same a).trans yes, (same b).trans no, ?_⟩
  intro i hi
  simp [Splice.splice, agree i hi]

end

variable [DecidableEq J] [Fintype J]

theorem apart (off : k ∉ neighbors B j) (ne : k ≠ j) {i : I} (mem : i ∈ B k) :
    i ∉ B j := fun h => off (mem_neighbors.mpr ⟨ne, i, h, mem⟩)

theorem outside_same (uses : Uses B G) (off : k ∉ neighbors B j) (ne : k ≠ j)
    (F : Face I) (x y : Input I) (agree : ∀ i, i ∉ B j → x i = y i) :
    rest (G k) F x = rest (G k) F y := by
  apply uses k
  intro i hi
  simp [write, agree i (apart off ne hi)]

variable [DecidableEq I]

theorem other_same (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (ne : k ≠ j) (p : Finset J) (x y : Input I) (agree : ∀ i, i ∉ B j → x i = y i) :
    rest (G k) (impose B G F j p) x = rest (G k) (impose B G F j p) y := by
  by_cases near : k ∈ neighbors B j
  · by_cases live : Varies (rest (G k) F)
    · rw [imposed_gate force live near, imposed_gate force live near]
    rw [constant_gate good live _ _ x y, constant_gate good live _ _ y y]
  rw [preserved_gate uses near, preserved_gate uses near]
  exact outside_same uses near ne F x y agree

/-- The single-bit map through which the section factors. -/
def context (H : Input J → Bool) (B : J → Finset I) (G : J → Input I → Bool)
    (F : Face I) (j : J) (p : Finset J) (x : Input I) (v : Bool) :=
  H (Splice.pin j v (gates G (impose B G F j p) x))

theorem context_mono (up : Monotone H) (B : J → Finset I) (G : J → Input I → Bool)
    (F : Face I) (j : J) (p : Finset J) (x : Input I) :
    Monotone (context H B G F j p x) := by
  intro a b le
  apply up
  intro k
  by_cases h : k = j
  · simpa [Splice.pin, h] using le
  simp [Splice.pin, h]

variable [Fintype I]

theorem section_eq (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (comp : ∀ x, f x = H (fun k => G k x)) (j : J) (p : Finset J) (x u : Input I) :
    rest f (impose B G F j p) (Splice.splice (support (rest (G j) F)) u x) =
      context H B G F j p x (rest (G j) F u) := by
  refine (comp _).trans ?_
  apply congrArg H
  funext k
  by_cases h : k = j
  · subst k
    rw [Splice.pin, if_pos rfl]
    apply (preserved_gate uses (not_neighbor B j) F p _).trans
    apply support_agree
    exact fun i hi => by simp [Splice.splice, hi]
  rw [Splice.pin, if_neg h]
  apply other_same uses force good h
  intro i out
  have miss : i ∉ support (rest (G j) F) := fun hi => out (uses.support F j hi)
  simp [Splice.splice, miss]

theorem active_section (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H) (j : J) (p : Finset J)
    (x : Input I)
    (active : Splice.Active (rest f (impose B G F j p)) (support (rest (G j) F)) x) :
    ∀ u, rest f (impose B G F j p) (Splice.splice (support (rest (G j) F)) u x) =
      rest (G j) F u := by
  obtain ⟨a, b, diff⟩ := active
  simp only [section_eq uses force good comp] at diff
  intro u
  rw [section_eq uses force good comp]
  exact monotone_choice (context_mono up _ _ _ _ _ _) diff _

theorem imposed_switch (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H) (j : J) (p : Finset J) :
    Splice.Switch (rest f (impose B G F j p)) (support (rest (G j) F)) := by
  intro x y a c u
  rw [active_section uses force good comp up j p x a,
    active_section uses force good comp up j p y c]

theorem imposed_essential (uses : Uses B G) (force : Forces B G) (good : Untouched B G F)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H) (j : J) (p : Finset J)
    (x : Input I)
    (active : Splice.Active (rest f (impose B G F j p)) (support (rest (G j) F)) x) :
    ∀ i ∈ support (rest (G j) F), Splice.Essential (rest f (impose B G F j p)) i :=
  fun _ h => essential_of_section (active_section uses force good comp up j p x active)
    (mem_support.mp h)

end Direct.Section.Skip
