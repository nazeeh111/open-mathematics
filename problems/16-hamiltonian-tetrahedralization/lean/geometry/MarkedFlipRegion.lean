import MarkedFlipConstruction
import MarkedFlipTwo

/-!
For every host, the consecutive interval in the final traversal fills
exactly its own former region. The region is either a single retained
cone or the union of the two assigned cones. Distinct intervals are
disjoint as sets of positions.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {p : Space} {k m : ℕ} {A I O : Finset Space}
  {H E F : Fin k → Finset Space} {D : Fin m → Finset Space}
  {f : Fin m → Fin k} {B : Fin k → Piece p} {t : Fin (Size B) → Finset Space}

theorem slot_interval (B : Fin k → Piece p) (i : Fin k) (q : Fin (Size B)) :
    q ∈ range (slot B i) ↔
      Order.offset (lengths B) i ≤ q.val ∧
      q.val < Order.offset (lengths B) i + (B i).size := by
  constructor
  · rintro ⟨j,rfl⟩
    change Order.offset (lengths B) i ≤ Order.offset (lengths B) i + j.val ∧
      Order.offset (lengths B) i + j.val < Order.offset (lengths B) i + (B i).size
    omega
  · rintro ⟨low,high⟩
    refine ⟨⟨q.val - Order.offset (lengths B) i, by omega⟩,Fin.ext ?_⟩
    change Order.offset (lengths B) i + (q.val - Order.offset (lengths B) i) = q.val
    omega

theorem slot_disjoint (B : Fin k → Piece p) {i j : Fin k} (ne : i ≠ j) :
    Disjoint (range (slot B i)) (range (slot B j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,eq⟩
  have same : (⟨j,b⟩ : Order.Index (lengths B)) = ⟨i,a⟩ :=
    Order.position_injective (lengths B) eq
  exact ne (congrArg Sigma.fst same.symm)

theorem Assembly.eval_at (r : Assembly A H D E F I O f B t) (i : Fin k)
    (j : Fin (B i).size) (q : Fin (Size B))
    (index : q.val = (∑ h ∈ Finset.univ.filter (fun h => h < i), (B h).size) + j.val) :
    t q = (B i).cells j := by
  have same : q = slot B i j := Fin.ext (index.trans (slot_val B i j).symm)
  exact (congrArg t same).trans (r.eval i j)

theorem Assembly.local_solid (r : Assembly A H D E F I O f B t) (i : Fin k) (x : Space) :
    (∃ q ∈ range (slot B i), x ∈ convexHull ℝ (t q : Set Space)) ↔
      x ∈ convexHull ℝ (H i : Set Space) ∨
        ∃ j, f j = i ∧ x ∈ convexHull ℝ (D j : Set Space) := by
  have localCover :
      (∃ q ∈ range (slot B i), x ∈ convexHull ℝ (t q : Set Space)) ↔
        x ∈ convexHull ℝ ((B i).sites : Set Space) := by
    rw [← (B i).mesh.covers,Set.mem_iUnion]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,hx⟩
      exact ⟨j,by rw [← r.eval]; exact hx⟩
    · rintro ⟨j,hx⟩
      exact ⟨slot B i j,⟨j,rfl⟩,by rw [r.eval]; exact hx⟩
  rw [localCover]
  constructor
  · intro hx
    obtain ⟨X,hX,mem⟩ := (B i).old_cover hx
    rcases (r.allocation.owns i X).mp hX with e | ⟨j,e,e'⟩
    · exact .inl (e ▸ mem)
    · exact .inr ⟨j,e,e' ▸ mem⟩
  · rintro (hx | ⟨j,eq,hx⟩)
    · have sub := (B i).old_subset ((r.allocation.owns i (H i)).mpr (.inl rfl))
      exact convexHull_mono (Finset.coe_subset.mpr sub) hx
    · have sub := (B i).old_subset ((r.allocation.owns i (D j)).mpr (.inr ⟨j,eq,rfl⟩))
      exact convexHull_mono (Finset.coe_subset.mpr sub) hx

theorem Assembly.pair_region (r : Assembly A H D E F I O f B t) (j : Fin m) :
    (⋃ q ∈ range (slot B (f j)), convexHull ℝ (t q : Set Space)) =
      convexHull ℝ (H (f j) : Set Space) ∪ convexHull ℝ (D j : Set Space) := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_union,exists_prop]
  rw [r.local_solid]
  constructor
  · rintro (h | ⟨l,eq,h⟩)
    · exact .inl h
    · exact .inr (r.injective eq ▸ h)
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨j,rfl,h⟩

theorem Assembly.unchanged (r : Assembly A H D E F I O f B t) (i : Fin k)
    (unused : i ∉ range f) : (B i).size = 1 ∧ ∀ q ∈ range (slot B i), t q = H i := by
  obtain ⟨proof,eq⟩ := r.kept i unused
  refine ⟨by rw [eq]; rfl,?_⟩
  rintro _ ⟨j,rfl⟩
  rw [r.eval]
  have same : ∀ a, (B i).cells a = H i := by
    rw [eq]
    exact fun _ => rfl
  exact same j

#print axioms slot_interval
#print axioms slot_disjoint
#print axioms Assembly.eval_at
#print axioms Assembly.pair_region
#print axioms Assembly.unchanged

end PolytopeGeometry.MarkedFlip
