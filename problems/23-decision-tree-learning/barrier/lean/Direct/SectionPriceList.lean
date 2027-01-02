import Direct.SectionPriceReady
import Direct.SectionSkipCatalogue
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Sort

/-!
# Supplying the switch lists to the batch learner

Sort each support by coordinate and the resulting lists lexicographically.
This makes the output order deterministic. Both the recovery and length
bounds are simultaneous over the actual faces.
-/

open Finset UniformBarrier Direct.Section.Splice Direct.Repetition.Prune Direct.Repetition.Cut
namespace Direct.Section.Price

variable {I H J K : Type} [LinearOrder I]

def orderedSupports (U : Finset (Finset I)) : List (Finset I) :=
  ((U.image fun S => S.sort (· ≤ ·)).sort (· ≤ ·)).map List.toFinset

theorem mem_orderedSupports {U : Finset (Finset I)} {S : Finset I} :
    S ∈ orderedSupports U ↔ S ∈ U := by
  rw [orderedSupports, List.mem_map]
  constructor
  · rintro ⟨xs, h, rfl⟩
    obtain ⟨T, ht, rfl⟩ := mem_image.mp ((mem_sort _).mp h)
    rwa [sort_toFinset]
  intro h
  exact ⟨_, (mem_sort _).mpr (mem_image_of_mem _ h), sort_toFinset _ _⟩

theorem length_orderedSupports (U : Finset (Finset I)) :
    (orderedSupports U).length = U.card := by
  rw [orderedSupports, List.length_map, length_sort]
  apply card_image_of_injective
  intro S T eq
  simpa only [sort_toFinset] using congrArg List.toFinset eq

omit [LinearOrder I] in
theorem rest_mono {f : Event I} (up : Monotone f) (F : Face I) : Monotone (rest f F) := by
  intro x y h
  apply up
  intro i
  cases e : F i
  · simpa [write, e] using h i
  · simp [write, e]

variable [Fintype I] [Fintype H] [Fintype J] [LinearOrder J] [Fintype K]
    {V : H → Input I} {W : J → Input (I ⊕ I)} {M : K → Input (I ⊕ I)}
    {order : List I} {d b ℓ : ℕ} {τ : ℚ} {t : DT I}

def faceData (V : H → Input I) (W : J → Input (I ⊕ I)) (M : K → Input (I ⊕ I))
    (order : List I) (b ℓ : ℕ) (τ : ℚ) (f : Event I) (F : Face I) : List (Finset I) :=
  orderedSupports (catalogue V W M order b ℓ τ (rest f F))

theorem faceData_size {f : Event I} {F : Face I} {S : Finset I}
    (hit : S ∈ faceData V W M order b ℓ τ f F) : S.Nonempty ∧ S.card ≤ b :=
  catalogue_size (mem_orderedSupports.mp hit)

theorem Ready.catalogues (ready : Ready V W M order d b ℓ τ)
    (up : Monotone t.run) (shallow : depth t ≤ d) :
    Skip.Catalogues (faceData V W M order b ℓ τ t.run) t.run b ℓ τ := by
  intro F A w B disj pins visible
  obtain ⟨nonempty, size, sw, used, active⟩ := visible
  have mono := rest_mono up F
  rw [faceData, mem_orderedSupports]
  rw [← run_prune] at mono sw used active ⊢
  exact ready.covers mono ((Depth.prune_depth _ _).trans shallow)
    disj pins nonempty size sw used active

theorem Ready.length (ready : Ready V W M order d b ℓ τ)
    (up : Monotone t.run) (shallow : depth t ≤ d) (F : Face I) :
    ((faceData V W M order b ℓ τ t.run F).length : ℚ) ≤ catalogueCap b ℓ τ := by
  have mono := rest_mono up F
  rw [faceData, length_orderedSupports]
  rw [← run_prune] at mono ⊢
  exact ready.bound mono ((Depth.prune_depth _ _).trans shallow)

end Direct.Section.Price
