import MarkedFlipStack

/-!
The prescribed-turn lemma stated on the unstacked input. The given
data consist of Q and its halfspaces, the apex location, a triangulated
surface away from the opening, the ordered visited triangles and the
omissions. The projection onto the plane of the opening is defined
by the formula for the ray parameter. The two boundary marks of W
are proved from these data.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {ι : Type} {Q : Finset Space} {p : Space} {R : HullRows Q ι} {u : ι}
    {T : Set (Finset Space)} {k m : ℕ}

/-- A triangulation of the boundary of Q away from one opening.
Every support row other than the opening is covered. -/
structure SurfaceAway (R : HullRows Q ι) (u : ι) (T : Set (Finset Space)) : Prop where
  triangles : ∀ X ∈ T, X.card = 3 ∧ X ⊆ Q
  support : ∀ X ∈ T, ∃ i, i ≠ u ∧ (∀ x ∈ X, R.h i x = R.b i) ∧
    {x | R.h i x = R.b i} ⊆ (affineSpan ℝ (X : Set Space) : Set Space)
  cover : ∀ i, i ≠ u → ∀ x ∈ convexHull ℝ (Q : Set Space),
    R.h i x = R.b i → ∃ X ∈ T, x ∈ convexHull ℝ (X : Set Space)
  meet : ∀ X ∈ T, ∀ Y ∈ T, Fits X Y

namespace Stacked

def project (p : Space) (R : HullRows Q ι) (u : ι) (v : Space) : Space :=
  rayPoint p v (gap p R u / (R.h u p - R.h u v))

theorem projection (s : Stacked p R u) {v : Space} (hv : v ∈ Q) :
    (∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ project p R u v = rayPoint p v t) ∧
    R.h u (project p R u v) = R.b u := by
  have le := (R.describes v).mp (subset_convexHull ℝ _ hv) u
  have pos := sub_pos.mpr (lt_of_le_of_lt le s.beyond)
  refine ⟨⟨_,div_pos s.gap_pos pos,(div_le_one pos).mpr (sub_le_sub_left le _),rfl⟩,?_⟩
  rw [project,rayPoint,map_add,map_smul,map_sub,smul_eq_mul,← neg_sub (R.h u p) (R.h u v),
      mul_neg,div_mul_cancel₀ _ pos.ne',gap]
  ring

theorem far (s : Stacked p R u) (base : SurfaceAway R u T) (hne : T.Nonempty) :
    FarSurface p s.rows T := by
  refine ⟨Finset.mem_insert_self _ _,hne,?_,?_,?_,base.meet⟩
  · intro X hx
    obtain ⟨three,sub⟩ := base.triangles X hx
    exact ⟨three,Finset.Subset.trans sub (Finset.subset_insert _ _)⟩
  · intro X hx
    obtain ⟨i,ne,tight,plane⟩ := base.support X hx
    exact ⟨some (false,⟨i,ne⟩),s.below i ne,tight,plane⟩
  · intro i off x hx eq
    rcases i with _ | ⟨b,j⟩
    · exact ((lt_irrefl (R.h u p)) off).elim
    cases b
    · exact base.cover j j.property x (s.far_mem hx j eq) eq
    · exact ((apex_eq p R j).not_lt off).elim

/-- Full-dimensionality forces at least one vertex strictly below
the opening. This also rules out an identically tight side equation. -/
theorem depth (s : Stacked p R u) (full : affineSpan ℝ (Q : Set Space) = ⊤) :
    ∃ q ∈ Q, R.h u q < R.b u := by
  by_contra hn
  have tight (q : Q) : R.h u q = R.b u :=
    le_antisymm ((R.describes q).mp (subset_convexHull ℝ _ q.property) u)
      (le_of_not_gt (fun h => hn ⟨q,q.property,h⟩))
  have mem : p ∈ affineSpan ℝ (range ((↑) : Q → Space)) := by
    rw [Subtype.range_coe]
    change p ∈ affineSpan ℝ (Q : Set Space)
    rw [full]
    trivial
  obtain ⟨w,one,eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype mem
  rw [Finset.affineCombination_eq_linear_combination _ _ _ one] at eq
  have val := congrArg (R.h u) eq
  simp only [map_sum,map_smul,smul_eq_mul,tight,← Finset.sum_mul,one,one_mul] at val
  exact s.beyond.ne val.symm

/-- A base on the far surface and an edge of that base on the opening
give a marked boundary triangle of the stacked hull. -/
theorem mark (s : Stacked p R u) (base : SurfaceAway R u T)
    (full : affineSpan ℝ (Q : Set Space) = ⊤)
    {X : Finset Space} (hx : X ∈ T) {a c : Space}
    (ac : ({a,c} : Finset Space) ⊆ X) (onA : R.h u a = R.b u) (onC : R.h u c = R.b u) :
    BoundaryMark (insert p Q) {p,a,c} := by
  obtain ⟨i,ne,tight,_⟩ := base.support _ hx
  let j : Side u := ⟨i,ne⟩
  have atEdge (x : Space) (hx' : x ∈ ({a,c} : Finset Space)) :
      wall p R j x = limit p R j := by
    have hu : R.h u x = R.b u := by
      rcases Finset.mem_insert.mp hx' with rfl | h
      · exact onA
      · exact (Finset.mem_singleton.mp h).symm ▸ onC
    have hj : R.h j x = R.b j := tight x (ac hx')
    rw [wall_apply,hu,hj,limit]
  refine ⟨wall p R j,limit p R j,?_,s.on_vertices (some (true,j)),?_⟩
  · intro x h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact apex_eq _ R j
    · exact atEdge x h'
  · obtain ⟨q,hq,lt⟩ := s.depth full
    have qle := (R.describes q).mp (subset_convexHull ℝ _ hq) j
    have inside : wall p R j q < limit p R j := by
      rw [wall_apply,limit]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt (s.slack_pos j))
        (mul_le_mul_of_nonneg_left qle s.gap_pos.le)
    refine ⟨p + (p-q),?_⟩
    rw [map_add,map_sub,apex_eq]
    exact lt_add_of_pos_right _ (sub_pos.mpr inside)

end Stacked

/-- The prescribed-turn conclusion for the polytope Q and a point
stacked beyond its opening. The k visited triangles are ordered after
deleting the opening. The m remaining triangles are unordered.
Each omission needs a single crossing on the computed projection.

Only the vertices of the opening appearing in the two marked edges
are used. The argument permits a larger opening in the same plane. -/
theorem stacked_marked_case [Fintype ι] (a b c : Space) {H : Fin k → Finset Space}
    {D : Fin m → Finset Space} (s : Stacked p R u)
    (full : affineSpan ℝ (Q : Set Space) = ⊤) (base : SurfaceAway R u (oldCells H D))
    (onA : R.h u a = R.b u) (onB : R.h u b = R.b u) (onC : R.h u c = R.b u)
    (positive : 0 < k) (hosts : Function.Injective H) (missed : Function.Injective D)
    (separate : ∀ j i, D j ≠ H i) (edges : Fin (k+1) → Finset Space)
    (steps : ∀ i : Fin k, ((edges i.castSucc).card = 2 ∧ edges i.castSucc ⊆ H i) ∧
      ((edges i.succ).card = 2 ∧ edges i.succ ⊆ H i) ∧ edges i.castSucc ≠ edges i.succ)
    (first : edges 0 = {a,c}) (last : edges (Fin.last k) = {b,c})
    (free : ∀ j, ∃ i, CrossIn (Stacked.project p R u) (H i) (D j)) :
    ∃ (n : ℕ) (t : Fin n → Finset Space), HamiltonianMesh (insert p Q) t ∧
      k + m ≤ n ∧ n ≤ k + m + m ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ t j) ∧
      (∀ j, j.val + 1 = n → ({p,b,c} : Finset Space) ⊆ t j) := by
  let start : Fin k := ⟨0,positive⟩
  let finish : Fin k := ⟨k-1,by omega⟩
  have entry : ({a,c} : Finset Space) ⊆ H start := by
    rw [← first,← show start.castSucc = 0 from rfl]
    exact (steps start).1.2
  have ex : ({b,c} : Finset Space) ⊆ H finish := by
    have eq : finish.succ = Fin.last k := Fin.ext (by change k-1+1 = k; omega)
    rw [← last,← eq]
    exact (steps finish).2.1.2
  have rimA := s.mark base full (host_mem H D start) entry onA onC
  have rimB := s.mark base full (host_mem H D finish) ex onB onC
  have far := s.far base ⟨_,host_mem H D start⟩
  refine from_surface a b c far positive hosts missed separate edges steps first last rimA rimB
    (Stacked.project p R u) ?_ free
  intro v hv ne
  obtain ⟨t,pos,_,eq⟩ := (s.projection ((Finset.mem_insert.mp hv).resolve_left ne)).1
  exact ⟨t,pos,eq⟩

#print axioms Stacked.projection
#print axioms Stacked.far
#print axioms Stacked.mark
#print axioms stacked_marked_case

end PolytopeGeometry.MarkedFlip
