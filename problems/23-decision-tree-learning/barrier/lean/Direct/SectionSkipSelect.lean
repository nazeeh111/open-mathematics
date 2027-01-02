import Direct.SectionSkipCatalogue
import Direct.SectionSkipMenu

/-!
# Choosing a batch that preserves private inputs

In the proof, take the union of the listed essential supports in the
closed neighborhood and intersect with the current original group.
If an exclusive position is among the selected questions, the whole
essential support of its owner is selected, so the owner becomes
constant. The learner only needs the enumerated list of batches.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

variable {I J : Type} [LinearOrder I] [Fintype I] {B : J → Finset I}
    {G : J → Input I → Bool} {F : Face I} {i : I} {h j : J}
    {data : Face I → List (Finset I)} {b Δ : ℕ}

def listed (data : Face I → List (Finset I)) (G : J → Input I → Bool) (F : Face I)
    (j : J) : Finset I :=
  let D := support (rest (G j) F)
  if D ∈ data F then D else ∅

theorem mem_listed :
    i ∈ listed data G F j ↔ i ∈ support (rest (G j) F) ∧ support (rest (G j) F) ∈ data F := by
  by_cases h : support (rest (G j) F) ∈ data F <;> simp [listed, h]

theorem listed_size (uses : Uses B G) (width : ∀ k, (B k).card ≤ b)
    (data : Face I → List (Finset I)) (F : Face I) (j : J) :
    listed data G F j = ∅ ∨ listed data G F j ∈ data F ∧ (listed data G F j).card ≤ b := by
  by_cases h : support (rest (G j) F) ∈ data F
  · rw [listed, if_pos h]
    exact Or.inr ⟨h, (card_le_card (uses.support F j)).trans (width j)⟩
  · exact Or.inl (by simp [listed, h])

variable [DecidableEq J] [Fintype J]

/-- A witness for the enumeration. Its definition need not be known
to the learner. -/
def realBatch (data : Face I → List (Finset I)) (B : J → Finset I)
    (G : J → Input I → Bool) (F : Face I) (h : J) : Finset I :=
  B h ∩ (insert h (neighbors B h)).biUnion (listed data G F)

theorem realBatch_free (data : Face I → List (Finset I)) (B : J → Finset I)
    (G : J → Input I → Bool) (F : Face I) (h : J) :
    ∀ i ∈ realBatch data B G F h, F i = none := by
  intro i hi
  obtain ⟨k, _, hk⟩ := mem_biUnion.mp (mem_inter.mp hi).2
  exact support_free (mem_listed.mp hk).1

theorem realBatch_listed (data : Face I → List (Finset I)) (uses : Uses B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (F : Face I) (h : J) :
    realBatch data B G F h ∈ batchMenu data b (Δ+1) F := by
  have le : (insert h (neighbors B h)).card ≤ Δ+1 := by
    rw [card_insert_of_not_mem (not_neighbor _ _)]
    exact Nat.succ_le_succ (degree h)
  exact mem_batches _ (listed data G F) le (fun j _ => listed_size uses width data F j)
    ((card_le_card inter_subset_left).trans (width h)) inter_subset_right

theorem private_covered (uses : Uses B G)
    (hit : i ∈ realBatch data B G F h) (ex : Depth.exclusive B j i) :
    support (rest (G j) F) ⊆ realBatch data B G F h := by
  obtain ⟨inside, mem⟩ := mem_inter.mp hit
  obtain ⟨k, near, named⟩ := mem_biUnion.mp mem
  have hOwner := ex.2 h inside
  have kOwner := ex.2 k (uses.support F k (mem_listed.mp named).1)
  subst h k
  intro p hp
  exact mem_inter.mpr ⟨uses.support F j hp, mem_biUnion.mpr
    ⟨j, near, mem_listed.mpr ⟨hp, (mem_listed.mp named).2⟩⟩⟩

theorem Untouched.next (good : Untouched B G F) (uses : Uses B G)
    (data : Face I → List (Finset I)) (h : J) (x : Input I) :
    Untouched B G (assign F (realBatch data B G F h) x) := by
  intro j live i ex
  have free := realBatch_free data B G F h
  have out : i ∉ realBatch data B G F h := fun hit =>
    fixed_support free (private_covered uses hit ex) x live
  simpa [assign, out] using good j (live.under (assign_under free x)) i ex

variable {f : Input I → Bool} {H : Input J → Bool} {θ : ℚ}

theorem Catalogues.selects (lists : Catalogues data f b (Δ*b) (recordRate Δ θ))
    (uses : Uses B G) (force : Forces B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (comp : ∀ x, f x = H (fun k => G k x)) (up : Monotone H) (pos : 0 < θ) :
    Selects (offered (batchMenu data b (Δ+1))) (Untouched B G) f B θ := by
  intro F good h
  refine ⟨realBatch data B G F h, realBatch_listed data uses width degree F h,
    inter_subset_left, realBatch_free data B G F h, ?_, good.next uses data h⟩
  intro i hi _ miss
  apply le_of_not_ge
  intro high
  obtain ⟨j, near, inside, present⟩ :=
    lists.neighbor uses force width degree comp up good pos hi high
  exact miss (mem_inter.mpr ⟨hi, mem_biUnion.mpr
    ⟨j, near, mem_listed.mpr ⟨inside, present⟩⟩⟩)

end Direct.Section.Skip
