import TileDomain
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Data.Fintype.Pi

/-!
The intersections of a tile with its distinct translates are compact
convex sets. There are only finitely many of them, each lies in a
supporting hyperplane, and together they cover the entire boundary.
This uses no face-to-face assumption.
-/

open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

def cell (K : Set (EuclideanSpace ℝ (Fin n))) (z : Fin n → ℤ) :=
  z +ᵥ coordinates K

def face (K : Set (EuclideanSpace ℝ (Fin n))) (z : Fin n → ℤ) :=
  coordinates K ∩ cell K z

def neighbours (K : Set (EuclideanSpace ℝ (Fin n))) :=
  {z : Fin n → ℤ | z ≠ 0 ∧ (face K z).Nonempty}

theorem cell_image (K : Set (EuclideanSpace ℝ (Fin n))) (z : Fin n → ℤ) :
    cell K z = (fun x => integerCoordinates n z + x) '' coordinates K := rfl

theorem cell_compact (h : IsIntegerTile K) (z : Fin n → ℤ) : IsCompact (cell K z) :=
  (coordinates_compact h).image (continuous_const.add continuous_id)

theorem cell_convex (h : IsIntegerTile K) (z : Fin n → ℤ) : Convex ℝ (cell K z) :=
  (coordinates_convex h).translate (integerCoordinates n z)

@[simp] theorem cell_zero (K : Set (EuclideanSpace ℝ (Fin n))) :
    cell K 0 = coordinates K := by simp [cell_image]

theorem cell_open_part (h : IsIntegerTile K) (z : Fin n → ℤ) :
    (interior (cell K z)).Nonempty := by
  have hi : (interior (coordinates K)).Nonempty := by
    rw [interior_coordinates]
    exact h.2.2.1.image _
  let f := Homeomorph.addLeft (integerCoordinates n z)
  change (interior (f '' coordinates K)).Nonempty
  rw [← f.image_interior]
  exact hi.image _

theorem cell_closure (h : IsIntegerTile K) (z : Fin n → ℤ) :
    closure (interior (cell K z)) = cell K z := by
  rw [(cell_convex h z).closure_interior_eq_closure_of_nonempty_interior (cell_open_part h z),
    (cell_compact h z).isClosed.closure_eq]

theorem cells_cover (h : IsIntegerTile K) (x : Fin n → ℝ) : ∃ z, x ∈ cell K z := by
  let f := EuclideanSpace.equiv (Fin n) ℝ
  have hx : f.symm x ∈ ⋃ z : Fin n → ℤ, integerTranslate K z := by
    rw [h.2.2.2.2]
    exact mem_univ _
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx
  refine ⟨z,?_⟩
  rw [cell,coordinates_translate]
  exact ⟨f.symm x,hz,f.apply_symm_apply x⟩

theorem face_compact (h : IsIntegerTile K) (z : Fin n → ℤ) : IsCompact (face K z) :=
  (coordinates_compact h).inter_right (cell_compact h z).isClosed

theorem meets_finite (h : IsIntegerTile K) {D : Set (Fin n → ℝ)} (hd : IsCompact D) :
    {z : Fin n → ℤ | (D ∩ cell K z).Nonempty}.Finite := by
  obtain ⟨B,hB⟩ := (hd.prod (coordinates_compact h)).exists_bound_of_continuousOn
    (continuous_fst.sub continuous_snd).continuousOn
  obtain ⟨m,hm⟩ := exists_int_gt B
  have hf : {z : Fin n → ℤ | ∀ i, z i ∈ Icc (-m) m}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc (-m) m)
  refine hf.subset ?_
  rintro z ⟨x,hx,y,hy,hxy⟩
  change integerCoordinates n z + y = x at hxy
  have hb (i : Fin n) : |(z i : ℝ)| ≤ (m:ℝ) := by
    have he : x-y = integerCoordinates n z := sub_eq_of_eq_add hxy.symm
    have ht : ‖x-y‖ ≤ B := hB (x,y) ⟨hx,hy⟩
    rw [he] at ht
    exact (norm_le_pi_norm (integerCoordinates n z) i).trans (ht.trans hm.le)
  intro i
  have hv := abs_le.mp (hb i)
  change -m ≤ z i ∧ z i ≤ m
  exact_mod_cast hv

theorem neighbours_finite (h : IsIntegerTile K) : (neighbours K).Finite :=
  (meets_finite h (coordinates_compact h)).subset (fun _ hz => hz.2)

theorem exists_interface (h : IsIntegerTile K) {x : Fin n → ℝ}
    (hx : x ∈ frontier (coordinates K)) : ∃ z ∈ neighbours K, x ∈ face K z := by
  let D := Metric.closedBall x 1
  let F := {z : Fin n → ℤ | (D ∩ cell K z).Nonempty} \ {0}
  have hf : F.Finite := (meets_finite h (isCompact_closedBall x 1)).diff
  have closed : IsClosed (⋃ z ∈ F, cell K z) :=
    hf.isClosed_biUnion (fun z _ => (cell_compact h z).isClosed)
  have mem : x ∈ ⋃ z ∈ F, cell K z := by
    by_contra hne
    have hu := closed.isOpen_compl.mem_nhds
      (show x ∈ (⋃ z ∈ F, cell K z)ᶜ from hne)
    apply hx.2
    rw [mem_interior_iff_mem_nhds]
    apply mem_of_superset (inter_mem (Metric.closedBall_mem_nhds x zero_lt_one) hu)
    rintro y ⟨hy,hn⟩
    obtain ⟨z,hz⟩ := cells_cover h y
    by_cases h0 : z = 0
    · simpa only [h0,cell_zero] using hz
    · exact False.elim (hn (mem_iUnion₂.mpr ⟨z,⟨⟨y,hy,hz⟩,h0⟩,hz⟩))
  obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp mem
  have he : x ∈ face K z :=
    ⟨(coordinates_compact h).isClosed.frontier_subset hx, hx'⟩
  exact ⟨z,⟨hz.2,⟨x,he⟩⟩,he⟩

/-- Strict separation on the two interiors extends to weak
separation on the closed tiles. -/
theorem cells_separated (h : IsIntegerTile K) {z w : Fin n → ℤ} (hne : z ≠ w) :
    ∃ (f : (Fin n → ℝ) →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧
      (∀ x ∈ cell K z, f x ≤ c) ∧ (∀ x ∈ cell K w, c ≤ f x) := by
  obtain ⟨f,c,hl,hr⟩ := geometric_hahn_banach_open_open
    (cell_convex h z).interior isOpen_interior (cell_convex h w).interior isOpen_interior
    (translated_interiors_disjoint h hne)
  refine ⟨f,c,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := cell_open_part h z
    obtain ⟨y,hy⟩ := cell_open_part h w
    intro hf
    have bad := (hl x hx).trans (hr y hy)
    simp [hf] at bad
  · have le := closure_minimal (show interior (cell K z) ⊆ {x | f x ≤ c}
      from fun x hx => (hl x hx).le) (isClosed_le f.continuous continuous_const)
    rw [cell_closure h] at le
    exact fun _ hx => le hx
  · have le := closure_minimal (show interior (cell K w) ⊆ {x | c ≤ f x}
      from fun x hx => (hr x hx).le) (isClosed_le continuous_const f.continuous)
    rw [cell_closure h] at le
    exact fun _ hx => le hx

theorem face_frontier (h : IsIntegerTile K) {z : Fin n → ℤ} (hn : z ≠ 0) :
    face K z ⊆ frontier (coordinates K) := by
  rintro x ⟨hx,hz⟩
  refine ⟨subset_closure hx,?_⟩
  intro hi
  have disj : Disjoint (interior (cell K 0)) (interior (cell K z)) :=
    translated_interiors_disjoint h hn.symm
  rw [cell_zero] at disj
  have he : x ∈ closure (interior (cell K z)) := by rw [cell_closure h]; exact hz
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff.mp he (interior (coordinates K)) isOpen_interior hi
  exact Set.disjoint_left.mp disj hu hu'

theorem boundary_cells (h : IsIntegerTile K) :
    frontier (coordinates K) = ⋃ z ∈ neighbours K, face K z := by
  ext x
  rw [mem_iUnion₂]
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := exists_interface h hx
    exact ⟨z,hz,he⟩
  · rintro ⟨_,hz,hx⟩
    exact face_frontier h hz.1 hx

#print axioms boundary_cells
#print axioms cells_separated

end

end IntegerLatticeTiles
