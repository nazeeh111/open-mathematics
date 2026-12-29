import MarkedFlipBlocks

/-!
A certificate retaining the actual permutation of the cells. The global
index of local cell j at position i is j plus the sum of all earlier
block lengths. This relation is an exported field of the conclusion.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {p : Space} {k m : ℕ} {A I O : Finset Space}
  {H E F : Fin k → Finset Space} {D : Fin m → Finset Space}
  {f : Fin m → Fin k} {B : Fin k → Piece p}

def lengths (B : Fin k → Piece p) (i : Fin k) := (B i).size

abbrev Size (B : Fin k → Piece p) := ∑ i, lengths B i

/-- Positions are numbered starting at zero. -/
def slot (B : Fin k → Piece p) (i : Fin k) (j : Fin (B i).size) : Fin (Size B) :=
  Order.position (lengths B) ⟨i,j⟩

theorem slot_val (B : Fin k → Piece p) (i : Fin k) (j : Fin (B i).size) :
    (slot B i j).val = (∑ h ∈ Finset.univ.filter (fun h => h < i), (B h).size) + j.val := rfl

def flatten (B : Fin k → Piece p) (j : Fin (Size B)) : Finset Space :=
  let x := (Order.enumerate (lengths B)).symm j
  (B x.1).cells x.2

theorem flatten_eval (B : Fin k → Piece p) (i : Fin k) (j : Fin (B i).size) :
    flatten B (slot B i j) = (B i).cells j :=
  congrArg (fun x : Order.Index (lengths B) => (B x.1).cells x.2)
    ((Order.enumerate (lengths B)).symm_apply_apply ⟨i,j⟩)

theorem slot_surjective (B : Fin k → Piece p) (j : Fin (Size B)) :
    ∃ i a, slot B i a = j := by
  obtain ⟨⟨i,a⟩,eq⟩ := (Order.enumerate (lengths B)).surjective j
  exact ⟨i,a,eq⟩

theorem Allocation.apart (h : Allocation H D E F f B) (path : MarkedPath p A H D E F I O)
    (mesh : ConeMesh p A (oldCells H D)) {i j : Fin k} (ne : i ≠ j) :
    (B i).Apart (B j) := by
  intro X hx Y hy
  exact ⟨mesh.meets X (h.old hx) Y (h.old hy), fun eq => ne (h.unique path hx (eq.symm ▸ hy))⟩

theorem Allocation.link (h : Allocation H D E F f B) (path : MarkedPath p A H D E F I O)
    {i j : Fin k} (step : i.val + 1 = j.val) : (B i).leave = (B j).enter :=
  (h.exit i).trans ((path.link i j step).trans (h.entry j).symm)

/-- Keep the order fixed when proving the mesh. The per-piece
mesh, cross-piece intersections, seams and arithmetic of the order
all come from the previously checked geometry and ordering modules. -/
theorem Allocation.flatten_mesh (h : Allocation H D E F f B)
    (path : MarkedPath p A H D E F I O) (mesh : ConeMesh p A (oldCells H D)) :
    HamiltonianMesh A (flatten B) := by
  have positive (i : Fin k) : 0 < lengths B i := (B i).mesh.nonempty
  have tetra (j : Fin (Size B)) : (flatten B j).card = 4 ∧ flatten B j ⊆ A ∧
      affineSpan ℝ (flatten B j : Set Space) = ⊤ := by
    obtain ⟨i,a,rfl⟩ := slot_surjective B j
    rw [flatten_eval]
    obtain ⟨four,sub,full⟩ := (B i).mesh.tetra a
    exact ⟨four,Finset.Subset.trans sub ((B i).sites_subset
      (fun X hx => (mesh.tetra X (h.old hx)).2.1)),full⟩
  refine ⟨(Nat.add_pos_left path.positive _).trans_le (count_bound B).1,?_,tetra,?_,?_,?_⟩
  · intro x y eq
    obtain ⟨i,a,rfl⟩ := slot_surjective B x
    obtain ⟨j,b,rfl⟩ := slot_surjective B y
    rw [flatten_eval,flatten_eval] at eq
    by_cases same : i = j
    · subst j
      rw [(B i).mesh.distinct eq]
    · exact (((h.apart path mesh same).cross a b).2 eq).elim
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i =>
      convexHull_mono (Finset.coe_subset.mpr (tetra i).2.1)) ?_
    intro x hx
    obtain ⟨X,inOld,inX⟩ := mesh.covers x hx
    obtain ⟨i,hi⟩ := h.place inOld
    have y := convexHull_mono (Finset.coe_subset.mpr ((B i).old_subset hi)) inX
    rw [← (B i).mesh.covers] at y
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp y
    exact Set.mem_iUnion.mpr ⟨slot B i a,by rw [flatten_eval]; exact ha⟩
  · intro x y
    obtain ⟨i,a,rfl⟩ := slot_surjective B x
    obtain ⟨j,b,rfl⟩ := slot_surjective B y
    rw [flatten_eval,flatten_eval]
    by_cases same : i = j
    · subst j; exact (B i).mesh.meets a b
    · exact ((h.apart path mesh same).cross a b).1
  · intro x y succ
    obtain ⟨i,a,rfl⟩ := slot_surjective B x
    obtain ⟨j,b,rfl⟩ := slot_surjective B y
    rw [flatten_eval,flatten_eval]
    rcases Order.consecutive (lengths B) positive ⟨i,a⟩ ⟨j,b⟩ succ with
      ⟨q,c,d,e,e',step⟩ | ⟨step,last,first⟩
    · cases e
      cases e'
      exact (B _).mesh.follows _ _ step
    · change i.val + 1 = j.val at step
      have ne : i ≠ j := by omega
      rw [Finset.filter_mem_eq_inter,
        (h.apart path mesh ne).seam (h.link path step) (i := a) (j := b) last first,
        (B i).exit_face.1]

theorem Allocation.ends (h : Allocation H D E F f B) (path : MarkedPath p A H D E F I O) :
    (∀ j, j.val = 0 → I ⊆ flatten B j) ∧
    (∀ j, j.val + 1 = Size B → O ⊆ flatten B j) := by
  have pos (i : Fin k) : 0 < lengths B i := (B i).mesh.nonempty
  constructor
  · intro j hj
    obtain ⟨i,a,rfl⟩ := slot_surjective B j
    obtain ⟨hi,ha⟩ := Order.first (lengths B) pos ⟨i,a⟩ hj
    rw [flatten_eval,← path.first i hi,← h.entry]
    exact (B i).entry_face.2 a ha
  · intro j hj
    obtain ⟨i,a,rfl⟩ := slot_surjective B j
    obtain ⟨hi,ha⟩ := Order.last (lengths B) pos ⟨i,a⟩ hj
    rw [flatten_eval,← path.last i hi,← h.exit]
    exact (B i).exit_face.2 a ha

/-- The exact increase equals the number of strict changes. -/
theorem Allocation.exact_count (h : Allocation H D E F f B) (inj : Function.Injective f) :
    Size B = k + m + (Finset.univ.filter (fun i => (B i).size = 3)).card := by
  have step (i) : lengths B i =
      (1 + (B i).skipped) + (if (B i).size = 3 then 1 else 0) := by
    unfold lengths
    cases B i with
    | keep => rfl
    | pair _ _ n _ ex =>
      rcases ex.size with rfl | rfl <;> rfl
  unfold Size
  simp_rw [step]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h.sum inj,← Finset.sum_filter]
  simp

/-- A traversal with a verifiable assignment, pairwise disjoint old
cell pairs, exact local orders, and the position of every output cell. -/
structure Assembly (A : Finset Space) (H : Fin k → Finset Space)
    (D : Fin m → Finset Space) (E F : Fin k → Finset Space) (I O : Finset Space)
    (f : Fin m → Fin k) (B : Fin k → Piece p) (t : Fin (Size B) → Finset Space) : Prop where
  injective : Function.Injective f
  allocation : Allocation H D E F f B
  partition : ∀ X, X ∈ oldCells H D ↔ ∃! i, (B i).hasOld X
  disjoint : ∀ i j, i ≠ j →
    Disjoint ({H (f i), D i} : Set (Finset Space)) {H (f j), D j}
  changed : ∀ j, Changed (B (f j)) (H (f j)) (D j)
  kept : ∀ i, i ∉ range f → ∃ r : Retained p (H i) (E i) (F i),
    B i = .keep (H i) (E i) (F i) r
  eval : ∀ i j, t (slot B i j) = (B i).cells j
  mesh : HamiltonianMesh A t
  endpoints : (∀ j, j.val = 0 → I ⊆ t j) ∧ (∀ j, j.val + 1 = Size B → O ⊆ t j)
  count : Size B = k + m + (Finset.univ.filter (fun i => (B i).size = 3)).card
  bounds : k + m ≤ Size B ∧ Size B ≤ k + m + m

theorem Allocation.assemble (h : Allocation H D E F f B)
    (path : MarkedPath p A H D E F I O) (mesh : ConeMesh p A (oldCells H D))
    (inj : Function.Injective f) : Assembly A H D E F I O f B (flatten B) := by
  have bound := count_bound B
  rw [h.sum inj] at bound
  refine ⟨inj,h,h.partition path,fun i j ne => h.disjoint path inj ne,
    h.changed path,h.kept,flatten_eval B,h.flatten_mesh path mesh,h.ends path,
    h.exact_count inj,bound.1,?_⟩
  change (∑ i, (B i).size) ≤ k + m + m
  omega

theorem MarkedPath.assemble_choice (path : MarkedPath p A H D E F I O)
    (mesh : ConeMesh p A (oldCells H D)) (free : ∀ j, FreePair p (H (f j)) (D j)) :
    ∃ B : Fin k → Piece p, ∃ t, Assembly A H D E F I O f B t := by
  obtain ⟨inj,B,h⟩ := path.allocate_choice mesh free
  exact ⟨B,flatten B,h.assemble path mesh inj⟩

#print axioms Allocation.flatten_mesh
#print axioms Allocation.exact_count
#print axioms MarkedPath.assemble_choice

end PolytopeGeometry.MarkedFlip
