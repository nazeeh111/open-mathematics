import MarkedFlipCycle
import MeshInsertion

/-!
Every signed five-site configuration has five distinct extreme points.
More generally, stacking preserves the old extreme points as soon as
each old vertex belongs to some support missing the apex.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

theorem Signed.extreme {P : Points} {w : Mass} (s : Signed P w) :
    IsVertexSet (vertices P) := by
  constructor
  · rw [coe_vertices]; exact s.full
  intro y hy mem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  rw [coe_vertices] at mem
  obtain ⟨v,hv,support⟩ := weights_of_mem Set.diff_subset mem
  have zi : v i = 0 := support i (fun h => h.2 rfl)
  let u : Mass := fun k => if k = i then 1 else 0
  have iu : ∑ k, u k = 1 := by simp [u]
  have pu : ∑ k, u k • P k = P i := by simp [u,ite_smul]
  obtain ⟨t,eq⟩ := s.toRelation.unique (v := fun k => v k - u k) s.left.ne'
    (by rw [Finset.sum_sub_distrib,hv.total,iu,sub_self])
    (by simp only [sub_smul,Finset.sum_sub_distrib,hv.point,pu,sub_self])
  have nonneg (k : Site) (ne : k ≠ i) : 0 ≤ t * w k := by
    rw [← eq k]
    simpa only [u,if_neg ne,sub_zero] using hv.nonneg k
  have upper : t ≤ 0 := by
    by_contra bad
    have hp := lt_of_not_ge bad
    by_cases e : (3 : Site) = i
    · exact (not_lt_of_ge (nonneg 4 (by rw [← e]; decide))) (mul_neg_of_pos_of_neg hp s.neighbor)
    · exact (not_lt_of_ge (nonneg 3 e)) (mul_neg_of_pos_of_neg hp s.host)
  have lower : 0 ≤ t := by
    by_contra bad
    have hn := lt_of_not_ge bad
    by_cases e : (1 : Site) = i
    · exact (not_lt_of_ge (nonneg 2 (by rw [← e]; decide))) (mul_neg_of_neg_of_pos hn s.right)
    · exact (not_lt_of_ge (nonneg 1 e)) (mul_neg_of_neg_of_pos hn s.left)
  have hi := eq i
  simp only [le_antisymm upper lower,zero_mul,u,if_pos rfl,zi] at hi
  norm_num at hi

variable {ι : Type} {Q : Finset Space} {p : Space} {R : HullRows Q ι} {u : ι}

theorem Stacked.new_apex (s : Stacked p R u) : p ∉ Q :=
  fun mem => (not_le_of_gt s.beyond) ((R.describes p).mp (subset_convexHull ℝ _ mem) u)

theorem Stacked.vertices (s : Stacked p R u) (h : IsVertexSet Q)
    (seen : ∀ q ∈ Q, ∃ i, i ≠ u ∧ R.h i q = R.b i) : IsVertexSet (insert p Q) := by
  constructor
  · apply eq_top_iff.mpr
    rw [← h.1]
    exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.subset_insert p Q))
  intro x hx inside
  rcases Finset.mem_insert.mp hx with e | hx'
  · subst x
    have old : (↑(insert p Q : Finset Space) : Set Space) \ {p} ⊆ (Q : Set Space) := by
      rintro y ⟨hy,ne⟩
      exact (Finset.mem_insert.mp hy).resolve_left ne
    exact (not_le_of_gt s.beyond) ((R.describes p).mp (convexHull_mono old inside) u)
  obtain ⟨i,ne,tight⟩ := seen x hx'
  let F := {z | R.h i z = R.b i}
  let D := (↑(insert p Q : Finset Space) : Set Space) \ {x}
  have low : ∀ z ∈ D, z ∉ F → R.h i z < R.b i := by
    rintro z ⟨hz,_⟩ hn
    rcases Finset.mem_insert.mp hz with e | old
    · subst z; exact s.below i ne
    · exact lt_of_le_of_ne ((R.describes z).mp (subset_convexHull ℝ _ old) i) hn
  have cut := exposed_restrict (R.h i) (R.b i) (fun _ h => h) low inside
    (subset_convexHull ℝ F tight)
  apply h.2 x hx'
  refine convexHull_mono ?_ cut
  rintro z ⟨⟨hz,miss⟩,level⟩
  refine ⟨(Finset.mem_insert.mp hz).resolve_left ?_,miss⟩
  intro ep
  subst z
  exact (s.below i ne).ne level

variable {T : Finset (Finset Space)} {F : Finset Space} {k : ℕ}
    {C : Fin (k+2) → Finset Space}

/-- The count appearing in the traversal bound really is the number
of pre-existing cones, one for each triangle other than F. -/
theorem DualCycle.count (cycle : DualCycle T F C) :
    (T.erase F).card = k + (omitted T C).card := by
  let V := Finset.univ.image (visits C)
  have away : Disjoint V (omitted T C) := by
    apply Finset.disjoint_left.mpr
    intro X hV hM
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp hV
    exact (Finset.mem_filter.mp hM).2 ((cycle.split X).mpr (.inr ⟨i,e⟩))
  have whole : T.erase F = V ∪ omitted T C := by
    ext X
    rw [Finset.mem_erase,Finset.mem_union,omitted,Finset.mem_filter,cycle.split]
    constructor
    · rintro ⟨notF,mem⟩
      by_cases h : X ∈ range (visits C)
      · obtain ⟨i,e⟩ := h
        exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,e⟩)
      · exact Or.inr ⟨mem,not_or_intro notF h⟩
    · rintro (h | ⟨mem,out⟩)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_erase.mp (cycle.visited i)
      · exact ⟨fun e => out (.inl e),mem⟩
  rw [whole,Finset.card_union_of_disjoint away]
  simp [V,Finset.card_image_of_injective _ cycle.injective]

#print axioms Signed.extreme
#print axioms Stacked.vertices
#print axioms DualCycle.count

end PolytopeGeometry.MarkedFlip
