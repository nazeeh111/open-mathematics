import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Products of disjoint monotone DNFs

A Boolean word is the finset of its high positions. A factor has width r on
a set of positions if each positive word contains a forcing term of size
at most r there. An ownership map assigns each position to one factor.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I : Type} {r : ℕ} {f : Finset I → Prop}

def WidthOn (r : ℕ) (allowed : I → Prop) (f : Finset I → Prop) : Prop :=
  ∀ x, f x → ∃ s : Finset I, s ⊆ x ∧ s.card ≤ r ∧
    (∀ i ∈ s, allowed i) ∧ ∀ y, s ⊆ y → f y

def Split {A : Type} (r : ℕ) (own : I → A)
    (g : A → Finset I → Prop) (f : Finset I → Prop) : Prop :=
  (∀ a, WidthOn r (fun i => own i = a) (g a)) ∧
  ∀ x, f x ↔ ∀ a, g a x

def Product (r : ℕ) (f : Finset I → Prop) : Prop :=
  ∃ (A : Type) (_ : Finite A) (own : I → A) (g : A → Finset I → Prop), Split r own g f

def setBit (i : I) (b : Bool) (x : Finset I) :=
  if b then insert i x else x.erase i

def pin (f : Finset I → Prop) (i : I) (b : Bool) :=
  fun x => f (setBit i b x)

theorem single (h : WidthOn r (fun _ => True) f) : Product r f := by
  refine ⟨Unit, inferInstance, fun _ => (), fun _ => f, ?_, ?_⟩
  · intro a
    cases a
    simpa [WidthOn] using h
  · simp

theorem two {L : I → Prop} {u v : Finset I → Prop}
    (eq : ∀ x, f x ↔ u x ∧ v x)
    (hu : WidthOn r L u) (hv : WidthOn r (fun i => ¬ L i) v) : Product r f := by
  refine ⟨Bool, inferInstance, fun i => decide (L i),
    fun a => if a then u else v, ?_, ?_⟩
  · intro a
    cases a
    · simpa [WidthOn] using hv
    · simpa [WidthOn] using hu
  · intro x
    simp [eq x, Bool.forall_bool, and_comm]

theorem WidthOn.increasing {L : I → Prop} (h : WidthOn r L f) : Monotone f := by
  intro x y sub fx
  obtain ⟨s, sx, _, _, forces⟩ := h x fx
  exact forces y (sx.trans sub)

theorem Product.increasing (h : Product r f) : Monotone f := by
  obtain ⟨_, _, _, _, cap, eq⟩ := h
  intro x y sub fx
  exact (eq y).mpr fun a => (cap a).increasing sub ((eq x).mp fx a)

theorem WidthOn.after_pin {L : I → Prop} (h : WidthOn r L f) (i : I) (b : Bool) :
    WidthOn r L (pin f i b) := by
  intro x fx
  obtain ⟨s, sx, count, inside, forces⟩ := h (setBit i b x) fx
  refine ⟨s.erase i, ?_, (card_le_card (erase_subset _ _)).trans count, ?_, ?_⟩
  · intro j hj
    obtain ⟨ne, js⟩ := mem_erase.mp hj
    have hit := sx js
    cases b <;> simpa [setBit, ne] using hit
  · exact fun j hj => inside j (mem_of_mem_erase hj)
  · intro y sub
    apply forces
    intro j hj
    by_cases same : j = i
    · subst j
      have hit := sx hj
      cases b
      · simp [setBit] at hit
      · simp [setBit]
    have jy := sub (mem_erase.mpr ⟨same,hj⟩)
    cases b <;> simp [setBit, same, jy]

theorem Product.after_pin (h : Product r f) (i : I) (b : Bool) :
    Product r (pin f i b) := by
  obtain ⟨A, inst, own, g, cap, eq⟩ := h
  exact ⟨A, inst, own, fun a => pin (g a) i b, fun a => (cap a).after_pin i b,
    fun x => eq (setBit i b x)⟩

end Direct.Groups
