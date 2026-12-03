import PolytopeBipyramid
import PolytopeCone
import TwoPlaneSection
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
open Set
namespace PolytopeGeometry

/-- Opposite cones with different flat bases meet in exactly the intersection
of the two base hulls. The bases need not be triangulated for this lemma. -/
theorem opposite_cones_inter {A B : Set Space} {p q : Space}
    (hA : A.Nonempty) (hB : B.Nonempty) (height : Space →ₗ[ℝ] ℝ) (level : ℝ)
    (flatA : ∀ x ∈ A, height x = level) (flatB : ∀ x ∈ B, height x = level)
    (above : level < height p) (below : height q < level) :
    convexHull ℝ (insert p A) ∩ convexHull ℝ (insert q B) =
      convexHull ℝ A ∩ convexHull ℝ B := by
  have upper : convexHull ℝ (insert p A) ⊆ {x | level ≤ height x} := by
    apply convexHull_min _ (convex_halfSpace_ge height.isLinear level)
    rintro x (rfl | hx)
    · exact above.le
    · exact (flatA x hx).ge
  have lower : convexHull ℝ (insert q B) ⊆ {x | height x ≤ level} := by
    apply convexHull_min _ (convex_halfSpace_le height.isLinear level)
    rintro x (rfl | hx)
    · exact below.le
    · exact (flatB x hx).le
  have sliceEq {C : Set Space} (hne : C.Nonempty) (flat : ∀ x ∈ C, height x = level)
      {v : Space} (hv : height v ≠ level) :
      convexHull ℝ (insert v C) ∩ {x | height x = level} = convexHull ℝ C := by
    rw [show insert v C = C ∪ {v} by ext; simp [or_comm]]
    apply plane_section_eq_base hne (Set.singleton_nonempty v) height level flat
    rintro x ⟨hx, hz⟩
    rw [convexHull_singleton] at hx
    exact False.elim (hv (hx ▸ hz))
  apply Set.Subset.antisymm
  · rintro z ⟨hp,hq⟩
    have eq : height z = level := le_antisymm (lower hq) (upper hp)
    exact ⟨sliceEq hA flatA above.ne' ▸ ⟨hp,eq⟩, sliceEq hB flatB below.ne ▸ ⟨hq,eq⟩⟩
  · exact Set.inter_subset_inter (convexHull_mono (Set.subset_insert p A))
      (convexHull_mono (Set.subset_insert q B))

/-- The upper layer is traversed in base order; the lower layer is traversed
in reverse, crossing at the common final triangle. -/
def doubleConeOrder {n : ℕ} (t : Fin n → Finset Space) (p q : Space) :
    Fin (n+n) → Finset Space :=
  Fin.append (fun i => insert p (t i)) (fun j => insert q (t j.rev))

theorem doubleCone_planar_path {S : Finset Space} {n : ℕ} {t : Fin n → Finset Space}
    {height : Space →ₗ[ℝ] ℝ} {level : ℝ} (base : PlanarTrianglePath S t height level)
    (p q : Space) (above : level < height p) (below : height q < level)
    (crossing : ∃ c ∈ segment ℝ p q, c ∈ convexHull ℝ (S : Set Space)) :
    HamiltonianMesh (insert p (insert q S)) (doubleConeOrder t p q) := by
  classical
  have top := cone_planar_path base p above.ne'
  have bot := cone_planar_path base q below.ne
  have nonempty (i : Fin n) : (t i : Set Space).Nonempty :=
    Finset.card_pos.mp (by rw [(base.triangles i).1]; decide)
  have hS : (S : Set Space).Nonempty := (nonempty ⟨0,base.nonempty⟩).mono (base.triangles _).2.1
  have plane (i : Fin n) : ∀ x ∈ (t i : Set Space), height x = level :=
    fun x hx => base.on_plane x ((base.triangles i).2.1 hx)
  have hp (i : Fin n) : p ∉ t i := fun hx => above.ne' (plane i p hx)
  have hq (i : Fin n) : q ∉ t i := fun hx => below.ne (plane i q hx)
  have hpq : p ≠ q := by rintro rfl; linarith
  have unequal (i j : Fin n) : insert p (t i) ≠ insert q (t j) := by
    intro e
    have hh : p ∈ insert q (t j) := e ▸ Finset.mem_insert_self p _
    exact (Finset.mem_insert.mp hh).elim hpq (hp j)
  have common (i j : Fin n) : insert p (t i) ∩ insert q (t j) = t i ∩ t j := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl|hx,rfl|hy⟩
      · exact (hpq rfl).elim
      · exact (hp j hy).elim
      · exact (hq i hx).elim
      · exact ⟨hx,hy⟩
    · exact fun h => ⟨Or.inr h.1, Or.inr h.2⟩
  have cross (i j : Fin n) : convexHull ℝ ((insert p (t i) : Finset Space) : Set Space) ∩
      convexHull ℝ ((insert q (t j) : Finset Space) : Set Space) =
      convexHull ℝ (((insert p (t i) : Finset Space) : Set Space) ∩
        ((insert q (t j) : Finset Space) : Set Space)) := by
    rw [← Finset.coe_inter, common, Finset.coe_inter, Finset.coe_insert, Finset.coe_insert,
      opposite_cones_inter (nonempty i) (nonempty j) height level (plane i) (plane j) above below,
      base.meets]
  constructor
  · have := base.nonempty; omega
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [doubleConeOrder, Fin.append_left, Fin.append_right]
    · exact fun h => congrArg _ (top.distinct h)
    · exact fun h => (unequal _ _ h).elim
    · exact fun h => (unequal _ _ h.symm).elim
    · intro h
      exact congrArg _ (Fin.rev_injective (bot.distinct h))
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [doubleConeOrder, Fin.append_left]
      obtain ⟨hc, hs, hf⟩ := top.tetra i
      exact ⟨hc, hs.trans (Finset.insert_subset_insert _ (Finset.subset_insert q S)), hf⟩
    | right j =>
      rw [doubleConeOrder, Fin.append_right]
      obtain ⟨hc, hs, hf⟩ := bot.tetra j.rev
      exact ⟨hc, hs.trans (Finset.subset_insert p _), hf⟩
  · obtain ⟨c,hseg,hbase⟩ := crossing
    rw [Finset.coe_insert, Finset.coe_insert, hull_split_at_base hS hbase hseg, ← Finset.coe_insert,
      ← Finset.coe_insert, ← top.covers, ← bot.covers]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simpa only [doubleConeOrder, Fin.append_left, Fin.append_right] using hi⟩
      | right j => exact Or.inr ⟨j.rev, by simpa only [doubleConeOrder, Fin.append_left, Fin.append_right] using hi⟩
    · rintro (⟨i,hi⟩|⟨j,hj⟩)
      · exact ⟨i.castAdd n, by simpa only [doubleConeOrder, Fin.append_left, Fin.append_right] using hi⟩
      · exact ⟨Fin.natAdd n j.rev, by simpa only [doubleConeOrder, Fin.append_right, Fin.rev_rev] using hj⟩
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [doubleConeOrder, Fin.append_left, Fin.append_right]
    · apply top.meets
    · apply cross
    · rename_i j i
      simpa only [Set.inter_comm] using cross i j.rev
    · apply bot.meets
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [doubleConeOrder, Fin.append_left, Fin.append_right, Fin.coe_castAdd, Fin.coe_natAdd]
    · apply top.follows
    · rename_i i j
      intro h
      have ij : i = j.rev := by apply Fin.ext; change i.val = n - (j.val + 1); omega
      subst i
      rw [Finset.filter_mem_eq_inter, common, Finset.inter_self, (base.triangles _).1]
    · intro h; omega
    · rename_i i j
      intro h
      have backwards : j.rev.val + 1 = i.rev.val := by
        change n - (j.val + 1) + 1 = n - (i.val + 1); omega
      simpa only [Finset.filter_mem_eq_inter, Finset.inter_comm (insert q (t i.rev))]
        using bot.follows j.rev i.rev backwards

#print axioms opposite_cones_inter
#print axioms doubleCone_planar_path
end PolytopeGeometry
