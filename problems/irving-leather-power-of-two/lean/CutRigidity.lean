import IdealInjection
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Image

/-! Rigidity of generating comparisons under injections of ideal orders. -/
namespace IrvingLeather.Maximal
open Finset
noncomputable section
open scoped Classical

variable {X Y : Type} [PartialOrder X] [PartialOrder Y]
set_option maxHeartbeats 800000

def Apart (x y : X) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x
def Independent (s : Finset X) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Apart x y

/-- A new point cannot replace just one member of a largest cut. -/
def NoReplacement (m : ℕ) (X : Type) [PartialOrder X] : Prop :=
  ∀ s : Finset X, s.card = m → Independent s →
    ∀ u ∈ s, ∀ y ∉ s, (∀ v ∈ s, v ≠ u → Apart v y) → False

/-- x is a member of a cut in which y can be compared to at most x and u. -/
def Guard (m : ℕ) (x y : X) : Prop :=
  ∃ s : Finset X, s.card = m ∧ Independent s ∧ x ∈ s ∧ y ∉ s ∧
    ∃ u ∈ s, ∀ v ∈ s, v ≠ u → v ≠ x → Apart v y

theorem preserve_guard (m : ℕ) (p : NoReplacement m Y)
    (f : X → Y) (inj : Function.Injective f)
    (back : ∀ {x y}, f x ≤ f y → x ≤ y) {x y : X}
    (xy : x < y) (g : Guard m x y) : f x ≤ f y := by
  have apart : ∀ a b, Apart a b → Apart (f a) (f b) :=
    fun _ _ h => ⟨fun e => h.1 (back e), fun e => h.2 (back e)⟩
  obtain ⟨s,size,ind,hx,hy,u,hu,only⟩ := g
  have hi : Independent (s.image f) := by
    intro a ha b hb ne
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
    exact apart a b (ind _ ha' _ hb' (fun e => ne (congrArg f e)))
  apply Classical.byContradiction
  intro h
  refine p (s.image f) ((card_image_of_injective s inj).trans size) hi
    (f u) (mem_image_of_mem _ hu) (f y) ?_ ?_
  · intro e
    obtain ⟨z,hz,hzy⟩ := mem_image.mp e
    exact hy (inj hzy ▸ hz)
  · intro v hv ne
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    by_cases e : v = x
    · subst v
      exact ⟨h,fun z => not_le_of_gt xy (back z)⟩
    · exact apart v y (only v hv' (fun z => ne (congrArg f z)) e)

/-- The generating relation can for example consist of the consecutive
comparisons on each line of the history. -/
def Generated (r : X → X → Prop) :=
  (∀ x y, r x y → x < y) ∧
  ∀ x y, x < y → Relation.TransGen r x y

variable [Fintype X] [Fintype Y]

theorem preserves (F : MapOfIdeals X Y) (size : Fintype.card Y ≤ Fintype.card X)
    {m : ℕ} (p : NoReplacement m Y) {r : X → X → Prop}
    (gen : Generated r) (guard : ∀ x y, r x y → Guard m x y)
    {x y : X} (xy : x ≤ y) : F.label size x ≤ F.label size y := by
  have step : ∀ a b, r a b → F.label size a ≤ F.label size b :=
    fun a b h => preserve_guard m p _ (F.bijective size).1
      (F.reflects size) (gen.1 _ _ h) (guard a b h)
  rcases xy.eq_or_lt with e|lt
  · rw [e]
  · have path := gen.2 _ _ lt
    clear xy lt
    induction path with
    | single h => exact step _ _ h
    | tail _ h ih => exact le_trans ih (step _ _ h)

theorem rigid (F : MapOfIdeals X Y) (size : Fintype.card Y ≤ Fintype.card X)
    {m : ℕ} (p : NoReplacement m Y) {r : X → X → Prop}
    (gen : Generated r) (guard : ∀ x y, r x y → Guard m x y) :
    ∃ f : X ≃ Y, (∀ x y, f x ≤ f y ↔ x ≤ y) ∧
      ∀ S, Lower S → F.f S = S.image f := by
  let f := Equiv.ofBijective (F.label size) (F.bijective size)
  refine ⟨f,fun x y => ⟨F.reflects size,preserves F size p gen guard⟩,?_⟩
  intro S hs
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  refine (F.mem_label size x hs).trans ⟨mem_image_of_mem f,?_⟩
  intro h
  obtain ⟨z,hz,hzx⟩ := mem_image.mp h
  exact f.injective hzx ▸ hz

#print axioms preserve_guard
#print axioms rigid
end
end IrvingLeather.Maximal
