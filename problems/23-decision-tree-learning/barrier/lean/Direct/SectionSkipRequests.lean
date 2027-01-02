import Direct.SectionSkipDemand
import Direct.SectionPriceList
import Direct.SectionSpliceQueries

/-!
# Membership requests for discovering the menu

For each mask, ask for the endpoint labels of all the empirical edges
and the words in the scan of every retained anchor. Translate requests
back through the mask and the actual face. Agreement on this list gives
the same catalog, even on trial functions outside the learning promise.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

variable {I H J K : Type} [LinearOrder I] [Fintype I]
    {f g : Input I → Bool} {b ℓ : ℕ} {τ : ℚ}

def ones (x : Input I) := univ.filter fun i => x i = true

def asWords (U : Finset (Input I)) : List (Input I) :=
  (Price.orderedSupports (U.image ones)).map fun S i => decide (i ∈ S)

theorem mem_asWords {U : Finset (Input I)} {x : Input I} (h : x ∈ U) : x ∈ asWords U := by
  refine List.mem_map.mpr ⟨ones x, Price.mem_orderedSupports.mpr (mem_image_of_mem ones h), ?_⟩
  funext i
  simp [ones]

theorem asWords_length (U : Finset (Input I)) : (asWords U).length ≤ U.card := by
  rw [asWords, List.length_map, Price.length_orderedSupports]
  exact card_image_le

variable [Fintype H] {V : H → Input I}

def estimationInputs (V : H → Input I) : Finset (Input I) :=
  univ.biUnion fun i : I => univ.biUnion fun k => Splice.endpoints i (V k)

theorem anchors_replay (agree : Splice.Replies f g (estimationInputs V)) (b : ℕ) (τ : ℚ) :
    Price.anchors V f b τ = Price.anchors V g b τ := by
  have eq (i : I) : Direct.Fit.edge V f blank i = Direct.Fit.edge V g blank i := by
    unfold Direct.Fit.edge Direct.Fit.empirical
    apply congrArg (· / (Fintype.card H : ℚ))
    apply sum_congr rfl
    intro a _
    have both := (agree.row i).row a
    exact congrArg₂ disagree (both _ (mem_insert_self _ _))
      (both _ (mem_insert_of_mem (mem_singleton_self _)))
  simp only [Price.anchors, eq]

variable [Fintype J] [LinearOrder J] {W : J → Input (I ⊕ I)} {order : List I}

def directInputs (V : H → Input I) (W : J → Input (I ⊕ I)) (order : List I)
    (b : ℕ) (τ : ℚ) (f : Input I → Bool) : Finset (Input I) :=
  estimationInputs V ∪
    (Price.anchors V f b τ).biUnion fun i => Splice.questions W order f i b

theorem direct_replay (agree : Splice.Replies f g (directInputs V W order b τ f)) :
    Price.direct V W order b τ f = Price.direct V W order b τ g := by
  have same := anchors_replay agree.left b τ
  unfold Price.direct
  rw [← same]
  apply biUnion_congr rfl
  intro i hi
  exact Splice.candidates_replay (agree.right.part hi)

variable [Fintype K] {M : K → Input (I ⊕ I)}

def reads (V : H → Input I) (W : J → Input (I ⊕ I)) (M : K → Input (I ⊕ I))
    (order : List I) (b : ℕ) (τ : ℚ) (f : Input I → Bool) (F : Face I) : List (Input I) :=
  asWords (univ.biUnion fun k =>
    (directInputs V W order b (τ/2) (Price.masked (rest f F) (M k))).image
      fun x => write F (Price.applyMask (M k) x))

theorem reads_replay (V : H → Input I) (W : J → Input (I ⊕ I)) (M : K → Input (I ⊕ I))
    (order : List I) (b ℓ : ℕ) (τ : ℚ) :
    LocalReplay (reads V W M order b τ) (Price.faceData V W M order b ℓ τ) := by
  intro f g F agree
  have same (k : K) :
      Price.direct V W order b (τ/2) (Price.masked (rest f F) (M k)) =
      Price.direct V W order b (τ/2) (Price.masked (rest g F) (M k)) := by
    apply direct_replay
    intro x hx
    exact agree _ (mem_asWords (mem_biUnion.mpr
      ⟨k, mem_univ _, mem_image_of_mem _ hx⟩))
  simp only [Price.faceData, Price.catalogue, Price.masked_list, same]

end Direct.Section.Skip
