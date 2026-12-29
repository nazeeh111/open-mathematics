import MarkedFlipVertices

/-!
An actual vertex set is preserved by stacking. Taking a ray from
another vertex of the opening shows that each original extreme point
also belongs to a support other than the opening. This removes the
need to list a support per old vertex.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {ι : Type} {Q : Finset Space} {p a b c : Space} {R : HullRows Q ι} {u : ι}
    {T : Finset (Finset Space)} {F : Finset Space} {k : ℕ}
    {C : Fin (k+2) → Finset Space}

/-- If a ray starting at another input point passes through an
indispensable vertex, the vertex must be its last point in the hull. -/
private theorem terminal (V : IsVertexSet Q) {r q y : Space}
    (hr : r ∈ Q) (hq : q ∈ Q) (diff : q ≠ r)
    (hy : y ∈ convexHull ℝ (Q : Set Space)) (through : q ∈ segment ℝ r y) : y = q := by
  obtain ⟨α,β,ha,hb,one,eq⟩ := through
  by_cases zero : α = 0
  · have h : β = 1 := by linarith only [one,zero]
    simpa [zero,h] using eq
  have pos := lt_of_le_of_ne ha (Ne.symm zero)
  let S := (Q : Set Space) \ {q}
  have rS : r ∈ S := ⟨hr,diff.symm⟩
  have decomp : (Q : Set Space) = insert q S := by
    ext x
    simp only [S,Set.mem_insert_iff,Set.mem_diff,Set.mem_singleton_iff]
    by_cases h : x = q
    · subst x; simp [hq]
    · simp [h]
  rw [decomp,convexHull_insert (show S.Nonempty from ⟨r,rS⟩)] at hy
  obtain ⟨q',mem,z,hz,δ,ε,_,he,total,reflY⟩ := mem_convexJoin.mp hy
  have e : q' = q := mem
  subst q'
  let m := α + β * ε
  have hm : 0 < m := add_pos_of_pos_of_nonneg pos (mul_nonneg hb he)
  have normalized : α/m + (β * ε)/m = 1 := by rw [← add_div]; exact div_self hm.ne'
  have rep : (α/m) • r + ((β*ε)/m) • z = q := by
    apply smul_right_injective Space hm.ne'
    dsimp only
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hm.ne',mul_div_cancel₀ _ hm.ne']
    rw [← reflY] at eq
    funext i
    have coord := congrFun eq i
    dsimp only [m,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at coord ⊢
    linear_combination coord - q i * one - (β * q i) * total
  have inside : q ∈ convexHull ℝ S := by
    rw [← rep]
    exact (convex_convexHull ℝ S) (subset_convexHull ℝ _ rS) hz
      (div_nonneg ha hm.le) (div_nonneg (mul_nonneg hb he) hm.le) normalized
  exact (V.2 q hq inside).elim

theorem Opening.far_vertex [Fintype ι] (op : Opening R u F)
    (V : IsVertexSet Q) {q : Space} (hq : q ∈ Q) :
    ∃ i, i ≠ u ∧ R.h i q = R.b i := by
  have different : ∃ r ∈ F, q ≠ r := by
    by_contra bad
    have tiny : F ⊆ {q} := by
      intro y hy
      exact Finset.mem_singleton.mpr ((Classical.byContradiction fun h => bad ⟨y,hy,h⟩).symm)
    have lower := Finset.card_le_card tiny
    rw [op.three,Finset.card_singleton] at lower
    omega
  obtain ⟨r,hr,diff⟩ := different
  have member := op.sites hr
  have tight := (op.facet r member).mpr hr
  obtain ⟨i,y,off,hy,eq,seg⟩ := supported_exit R member (subset_convexHull ℝ _ hq) diff
  have final := terminal V member hq diff hy seg
  subst y
  exact ⟨i,fun h => off.ne (by rw [h,tight]),eq⟩

theorem Opening.vertex_set [Fintype ι] (op : Opening R u F)
    (s : Stacked p R u) (V : IsVertexSet Q) : IsVertexSet (insert p Q) :=
  s.vertices V (fun _ h => op.far_vertex V h)

/-- The marked traversal in terms of the actual input and output
vertex sets. The lower bound is the number of original cones and the
extra cells are bounded by the number of omitted triangles. -/
theorem traversal [Fintype ι] (s : Stacked p R u)
    (V : IsVertexSet Q) (op : Opening R u {a,b,c})
    (base : SurfaceAway R u (↑(T.erase {a,b,c}) : Set (Finset Space)))
    (inc : SideIncidence T) (cycle : DualCycle T {a,b,c} C)
    (first : cycleEdge C 0 = {a,c}) (last : cycleEdge C (Fin.last k) = {b,c})
    (free : ∀ X ∈ T, X ∉ range C → ∃ Y ∈ range C, CrossIn (Stacked.project p R u) Y X) :
    IsVertexSet (insert p Q) ∧ ∃ (n : ℕ) (t : Fin n → Finset Space),
      HamiltonianMesh (insert p Q) t ∧ (∀ v ∈ insert p Q, ∃ i, v ∈ t i) ∧
      (T.erase {a,b,c}).card ≤ n ∧ n ≤ (T.erase {a,b,c}).card + (omitted T C).card ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ t j) ∧
      (∀ j, j.val + 1 = n → ({p,b,c} : Finset Space) ⊆ t j) := by
  have W := op.vertex_set s V
  obtain ⟨n,t,mesh,low,high,start,finish⟩ :=
    cycle_to_traversal s V.1 op base inc cycle first last free
  rw [cycle.count]
  exact ⟨W,n,t,mesh,fun _ h => vertices_used W mesh h,low,high,start,finish⟩


/-- Exactly the given triangle is cut out of the solid by a proper
support, with at least one input point strictly inside it. -/
structure ContactFacet (A S : Finset Space) : Prop where
  three : S.card = 3
  vertices : S ⊆ A
  support : ∃ (L : Space →ₗ[ℝ] ℝ) (d : ℝ),
    (∀ x ∈ convexHull ℝ (A : Set Space), L x ≤ d) ∧ (∃ q ∈ A, L q < d) ∧
    convexHull ℝ (A : Set Space) ∩ {x | L x = d} = convexHull ℝ (S : Set Space)

/-- A point in the opening plane and in Q belongs to the convex hull
of the opening's three vertices. -/
theorem Opening.section (op : Opening R u F) {x : Space}
    (mem : x ∈ convexHull ℝ (Q : Set Space)) (tight : R.h u x = R.b u) :
    x ∈ convexHull ℝ (F : Set Space) := by
  let plane := {z | R.h u z = R.b u}
  have sep : ∀ z ∈ (Q : Set Space), z ∉ plane → R.h u z < R.b u :=
    fun z hz hn => lt_of_le_of_ne ((R.describes z).mp (subset_convexHull ℝ _ hz) u) hn
  have cut := exposed_restrict (R.h u) (R.b u) (fun _ h => h) sep mem
    (subset_convexHull ℝ plane tight)
  refine convexHull_mono ?_ cut
  exact fun _ h => (op.facet _ h.1).mp h.2

/-- No far support contains the entire opening. Project a deeper
vertex onto the opening. It lands strictly inside every far support. -/
private theorem Opening.ne_other (op : Opening R u F) (s : Stacked p R u)
    (full : affineSpan ℝ (Q : Set Space) = ⊤) (i : Stacked.Side u) :
    ¬ ∀ v ∈ F, R.h i v = R.b i := by
  intro same
  obtain ⟨q,hq,deep⟩ := s.depth full
  let t := Stacked.gap p R u / (R.h u p - R.h u q)
  let y := Stacked.project p R u q
  have den := sub_pos.mpr (deep.trans s.beyond)
  have ht : 0 < t := div_pos s.gap_pos den
  have small : t < 1 := (div_lt_one den).mpr (sub_lt_sub_left deep _)
  have strict (j : ι) (ne : j ≠ u) : R.h j y < R.b j := by
    have le := (R.describes q).mp (subset_convexHull ℝ _ hq) j
    have bound : t * (R.h j q - R.h j p) ≤ t * (R.b j - R.h j p) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right le _) ht.le
    have less := mul_lt_mul_of_pos_right small (sub_pos.mpr (s.below j ne))
    change R.h j (p + t • (q-p)) < R.b j
    rw [map_add,map_smul,map_sub,smul_eq_mul]
    linarith only [bound,less]
  have tight : R.h u y = R.b u := (s.projection hq).2
  have mem : y ∈ convexHull ℝ (Q : Set Space) := by
    apply (R.describes y).mpr
    intro j
    by_cases e : j = u
    · subst j; exact tight.le
    · exact (strict j e).le
  have eq : R.h i y = R.b i := convexHull_min
    (show (F : Set Space) ⊆ {v | R.h i v = R.b i} from same)
    (convex_hyperplane (R.h i).isLinear _) (op.section mem tight)
  exact (strict i i.property).ne eq

/-- The two common sites of the opening and a far triangle are the
only old vertices on the resulting side support of W. -/
theorem Opening.contact (op : Opening R u F) (s : Stacked p R u)
    (full : affineSpan ℝ (Q : Set Space) = ⊤)
    (base : SurfaceAway R u (↑(T.erase F) : Set (Finset Space)))
    {X S : Finset Space} (hx : X ∈ T.erase F) (sub : S ⊆ X) (rim : S ⊆ F)
    (two : S.card = 2) : ContactFacet (insert p Q) (insert p S) := by
  obtain ⟨j,ne,hj,_⟩ := base.support X hx
  let i : Stacked.Side u := ⟨j,ne⟩
  let L := Stacked.wall p R i
  let d := Stacked.limit p R i
  have sQ : S ⊆ Q := Finset.Subset.trans rim op.sites
  have oldLe (q : Space) (hq : q ∈ Q) := (R.describes q).mp (subset_convexHull ℝ _ hq)
  have low {q : Space} (hq : q ∈ Q) (outside : q ∉ S) : L q < d := by
    have iq : R.h i q ≤ R.b i := oldLe q hq i
    have uq : R.h u q ≤ R.b u := oldLe q hq u
    rcases lt_or_eq_of_le uq with less | eq
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left less (s.slack_pos i))
        (mul_le_mul_of_nonneg_left iq s.gap_pos.le)
    have strict : R.h i q < R.b i := by
      apply lt_of_le_of_ne iq
      intro qi
      have fit : insert q S ⊆ F := Finset.insert_subset_iff.mpr
        ⟨(op.facet q hq).mp eq,rim⟩
      have all : F = insert q S := (Finset.eq_of_subset_of_card_le fit
        (by rw [op.three,Finset.card_insert_of_not_mem outside,two])).symm
      apply op.ne_other s full i
      rw [all]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | vS
      · exact qi
      · exact hj _ (sub vS)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left uq (s.slack_pos i).le)
      (mul_lt_mul_of_pos_left strict s.gap_pos)
  have tight : ∀ z ∈ insert p S, L z = d := by
    intro z hz
    rcases Finset.mem_insert.mp hz with e | mem
    · subst z; exact Stacked.apex_eq p R i
    have hu := (op.facet z (sQ mem)).mpr (rim mem)
    have h : R.h i z = R.b i := hj _ (sub mem)
    dsimp only [L,d]
    rw [Stacked.wall_apply,hu,h,Stacked.limit]
  have sep : ∀ z ∈ insert p Q, z ∉ insert p S → L z < d := by
    intro z hz out
    have nz : z ≠ p := fun e => out (Finset.mem_insert.mpr (.inl e))
    exact low ((Finset.mem_insert.mp hz).resolve_left nz)
      (fun h => out (Finset.mem_insert.mpr (.inr h)))
  have inc : insert p S ⊆ insert p Q := Finset.insert_subset_insert _ sQ
  have np : p ∉ S := fun h => s.new_apex (sQ h)
  refine ⟨by rw [Finset.card_insert_of_not_mem np,two],inc,L,d,?_,?_,?_⟩
  · exact fun _ h => s.le_rows h (some (true,i))
  · obtain ⟨q,hq,deep⟩ := s.depth full
    exact ⟨q,Finset.mem_insert_of_mem hq,low hq (fun h => deep.ne ((op.facet q hq).mpr (rim h)))⟩
  · let plane := {z | L z = d}
    apply Set.Subset.antisymm
    · rintro x ⟨mem,onPlane⟩
      have off : ∀ z ∈ (↑(insert p Q : Finset Space) : Set Space), z ∉ plane → L z < d :=
        fun z hz hn => sep z hz (fun h => hn (tight z h))
      have cut := exposed_restrict L d (fun _ h => h) off mem (subset_convexHull ℝ plane onPlane)
      refine convexHull_mono ?_ cut
      exact fun z h => Classical.byContradiction (fun hn => (sep z h.1 hn).ne h.2)
    · exact Set.subset_inter (convexHull_mono (Finset.coe_subset.mpr inc))
        (convexHull_min tight (convex_hyperplane L.isLinear _))

/-- Both prescribed marks are entire exposed triangles of W. -/
theorem DualCycle.contacts (cycle : DualCycle T {a,b,c} C) (s : Stacked p R u)
    (full : affineSpan ℝ (Q : Set Space) = ⊤) (op : Opening R u {a,b,c})
    (base : SurfaceAway R u (↑(T.erase {a,b,c}) : Set (Finset Space)))
    (first : cycleEdge C 0 = {a,c}) (last : cycleEdge C (Fin.last k) = {b,c}) :
    ContactFacet (insert p Q) {p,a,c} ∧ ContactFacet (insert p Q) {p,b,c} := by
  have len := cycle.length
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨k-1,by omega⟩
  have e : j.succ = Fin.last k := Fin.ext (by change k-1+1=k; omega)
  have left : ({a,c} : Finset Space) ⊆ visits C i := by
    rw [← first]
    exact Finset.inter_subset_right
  have right : ({b,c} : Finset Space) ⊆ visits C j := by
    rw [← last,← e]
    exact Finset.inter_subset_left
  exact ⟨op.contact s full base (cycle.visited i) left
      (by simp [Finset.insert_subset_iff]) (by rw [← first]; exact cycle.adjacent _),
    op.contact s full base (cycle.visited j) right
      (by simp [Finset.insert_subset_iff]) (by rw [← last]; exact cycle.adjacent _)⟩

#print axioms DualCycle.contacts
#print axioms Opening.vertex_set
#print axioms traversal

end PolytopeGeometry.MarkedFlip
