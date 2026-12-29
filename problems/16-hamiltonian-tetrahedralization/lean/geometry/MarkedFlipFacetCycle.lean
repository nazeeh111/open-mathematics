import MarkedFlipFacetRows

/-!
Translate finite incidence tests on five labels to the actual
triangle sets of the certified bipyramid in real three-space.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.FacetRows
open FiveSite

variable {ι : Type} [Fintype ι] {P : Points} {w : Mass} {k : ℕ}
    (f : FacetRows P w ι)

def triangles : Finset (Finset Space) := Finset.univ.image f.face

theorem mem_triangles (i : ι) : f.face i ∈ f.triangles :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [Fintype ι] in
theorem face_injective (inj : Function.Injective f.labels) :
    Function.Injective f.face := fun _ _ e => inj (Finset.image_injective f.signed.inj e)

theorem off_opening (inj : Function.Injective f.labels) (u : ι) :
    SurfaceAway f.rows u (↑(f.triangles.erase (f.face u)) : Set (Finset Space)) := by
  apply f.surface
  intro X
  constructor
  · intro h
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨i,fun e => ne (congrArg f.face e),rfl⟩
  · rintro ⟨i,ne,rfl⟩
    exact Finset.mem_erase.mpr ⟨fun h => ne (f.face_injective inj h), f.mem_triangles i⟩

theorem sides (few : ∀ i j k : ι, i ≠ j → j ≠ k → i ≠ k →
    (f.labels i ∩ f.labels j ∩ f.labels k).card ≤ 1) :
    SideIncidence f.triangles := by
  intro X hx Y hy Z hz xy yz xz S two subX subY subZ
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
  have sub : S ⊆ f.face i ∩ f.face j ∩ f.face q :=
    Finset.subset_inter (Finset.subset_inter subX subY) subZ
  have upper := few i j q (fun e => xy (congrArg _ e)) (fun e => yz (congrArg _ e))
    (fun e => xz (congrArg _ e))
  have lower := Finset.card_le_card sub
  rw [face,face,face,← Finset.image_inter _ _ f.signed.inj,← Finset.image_inter _ _ f.signed.inj,
    Finset.card_image_of_injective _ f.signed.inj,two] at lower
  omega

omit [Fintype ι] in
theorem edge_labels (C : Fin (k+2) → ι) (i : Fin (k+1)) :
    cycleEdge (f.face ∘ C) i =
      (f.labels (C i.castSucc) ∩ f.labels (C i.succ)).image P :=
  (Finset.image_inter _ _ f.signed.inj).symm

theorem cycle (inj : Function.Injective f.labels) (C : Fin (k+2) → ι) (u : ι)
    (length : 2 ≤ k) (first : C 0 = u) (last : C (Fin.last (k+1)) = u)
    (simple : ∀ i j : Fin (k+2), i.val < j.val → j.val < i.val + (k+1) → C i ≠ C j)
    (adjacent : ∀ i : Fin (k+1), (f.labels (C i.castSucc) ∩ f.labels (C i.succ)).card = 2) :
    DualCycle f.triangles (f.face u) (f.face ∘ C) := by
  refine ⟨length,fun i => f.mem_triangles (C i),congrArg f.face first,congrArg f.face last,?_,?_⟩
  · intro i j lt small eq
    exact simple i j lt small (f.face_injective inj eq)
  · intro i
    rw [f.edge_labels C,Finset.card_image_of_injective _ f.signed.inj,adjacent]

theorem single_omission (inj : Function.Injective f.labels) (C : Fin (k+2) → ι) (j : ι)
    (one : ∀ i, (¬ ∃ a, C a = i) ↔ i = j) :
    omitted f.triangles (f.face ∘ C) = {f.face j} := by
  ext X
  rw [omitted,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hx,out⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact congrArg f.face ((one i).mp (fun ⟨a,h⟩ => out ⟨a,congrArg f.face h⟩))
  · intro e
    subst X
    refine ⟨f.mem_triangles j,?_⟩
    rintro ⟨a,h⟩
    exact (one j).mpr rfl ⟨a,f.face_injective inj h⟩

end PolytopeGeometry.MarkedFlip.FacetRows
