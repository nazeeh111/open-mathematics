import MeshInsertion
import Mathlib.Analysis.Convex.Radon

/-!
A full triangular section retained by an arbitrary HamiltonianMesh.
No compatibility of the mesh with any other section is required.
-/

noncomputable section
open Set Module
open scoped Classical
namespace PolytopeGeometry.RetainedSection
set_option maxHeartbeats 900000

variable {n : ℕ} {A F : Finset Space} {t : Fin n → Finset Space}
  {L : Space →ₗ[ℝ] ℝ} {b : ℝ}

/-- The triangle is the full planar section and the only input
vertices on the plane are its corners. There is material on both sides. -/
structure Section (A F : Finset Space) (L : Space →ₗ[ℝ] ℝ) (b : ℝ) : Prop where
  size : F.card = 3
  on : ∀ v ∈ F, L v = b
  off : ∀ v ∈ A, L v = b → v ∈ F
  cut : ∀ z ∈ convexHull ℝ (A : Set Space), L z = b → z ∈ convexHull ℝ (F : Set Space)
  low : ∃ a ∈ A, L a < b
  high : ∃ a ∈ A, b < L a

def Below (L : Space →ₗ[ℝ] ℝ) (b : ℝ) (S : Finset Space) :=
  ∀ x ∈ S, L x ≤ b

theorem reverse (s : Section A F L b) : Section A F (-L) (-b) where
  size := s.size
  on := by intro x hx; simpa using congrArg Neg.neg (s.on x hx)
  off := by intro x hx eq; exact s.off x hx (by simpa using eq)
  cut := by intro x hx eq; exact s.cut x hx (by simpa using eq)
  low := by
    obtain ⟨x,h,k⟩ := s.high
    exact ⟨x,h,by simpa using neg_lt_neg k⟩
  high := by
    obtain ⟨x,h,k⟩ := s.low
    exact ⟨x,h,by simpa using neg_lt_neg k⟩

theorem dim : finrank ℝ Space = 3 := by rw [finrank_pi, Fintype.card_fin]

lemma single_tip {S : Finset Space} (cards : S.card = 4) (size : F.card = 3) (sub : F ⊆ S) :
    ∃ x ∉ F, S = insert x F := by
  have ne : ¬S ⊆ F := by
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨x, hx, notin⟩ := Finset.not_subset.mp ne
  refine ⟨x, notin, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hx,sub⟩) ?_).symm⟩
  simp [notin, size, cards]

variable (h : HamiltonianMesh A t)
include h

/-- Two disjoint sets of corners of any one cell have disjoint hulls. -/
theorem separate (i : Fin n) {U V : Set Space}
    (u : U ⊆ ↑(t i)) (v : V ⊆ ↑(t i)) (d : Disjoint U V) :
    Disjoint (convexHull ℝ U) (convexHull ℝ V) := by
  let f : ↥(t i) → Space := fun x => x
  have ran : Set.range f = (t i : Set Space) := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.2, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have card : Fintype.card ↥(t i) = 3+1 := by rw [Fintype.card_coe, (h.tetra i).1]
  have ind : AffineIndependent ℝ f := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ f card, ran, ← direction_affineSpan,
      (h.tetra i).2.2, AffineSubspace.direction_top, finrank_top, dim]
  have uv : Disjoint (f ⁻¹' U) (f ⁻¹' V) :=
    Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp d a b
  have out := ind.affineSpan_disjoint_of_disjoint uv
  rw [image_preimage_eq_of_subset (ran.symm ▸ u),
      image_preimage_eq_of_subset (ran.symm ▸ v)] at out
  exact out.mono (convexHull_subset_affineSpan U) (convexHull_subset_affineSpan V)

theorem owner_side (s : Section A F L b) {r : Fin n} (hr : F ⊆ t r) :
    Below L b (t r) ∨ Below (-L) (-b) (t r) := by
  obtain ⟨v, _, e⟩ := single_tip (h.tetra r).1 s.size hr
  rw [e]
  rcases le_total (L v) b with l | l
  · left
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | m
    · exact l
    exact (s.on _ m).le
  right
  intro y hy
  change -L y ≤ -b
  rcases Finset.mem_insert.mp hy with rfl | m
  · exact neg_le_neg l
  exact neg_le_neg (s.on _ m).ge

theorem no_straddle (s : Section A F L b) {r : Fin n} (hr : F ⊆ t r)
    (i : Fin n) {x y : Space} (hx : x ∈ t i) (hy : y ∈ t i)
    (lx : L x < b) (gy : b < L y) : False := by
  let D := L y - L x
  have pos : 0 < D := sub_pos.mpr (lt_trans lx gy)
  let a := (L y - b) / D
  let c := (b - L x) / D
  have add : a + c = 1 := by
    dsimp only [a,c]
    rw [← add_div, sub_add_sub_cancel, div_self pos.ne']
  let z := a • x + c • y
  have inz : z ∈ convexHull ℝ ({x,y} : Set Space) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp : x ∈ ({x,y} : Set Space)))
      (subset_convexHull ℝ _ (by simp : y ∈ ({x,y} : Set Space)))
      (div_pos (sub_pos.mpr gy) pos).le (div_pos (sub_pos.mpr lx) pos).le add
  have plane : L z = b := by
    dsimp only [z,a,c]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
      div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff pos.ne').mpr
    unfold D
    ring
  have small : ({x,y} : Set Space) ⊆ ↑(t i) := by
    intro v hv
    rcases hv with rfl | hv
    · exact hx
    rw [Set.mem_singleton_iff.mp hv]
    exact hy
  have ci := convexHull_mono (𝕜 := ℝ) small inz
  have cf := s.cut z (convexHull_mono (Finset.coe_subset.mpr (h.tetra i).2.1) ci) plane
  have common : z ∈ convexHull ℝ ((t i : Set Space) ∩ (t r : Set Space)) := by
    rw [← h.meets i r]
    exact ⟨ci, convexHull_mono (Finset.coe_subset.mpr hr) cf⟩
  let S : Set Space := ((t i : Set Space) ∩ (t r : Set Space)) ∩ (F : Set Space)
  have mem : z ∈ convexHull ℝ S := by
    rcases owner_side h s hr with u | u
    · exact exposed_restrict L b s.on (fun v hv nf =>
        lt_of_le_of_ne (u v hv.2) (fun e => nf (s.off _ ((h.tetra i).2.1 hv.1) e))) common cf
    · exact exposed_restrict (-L) (-b) (reverse s).on (fun v hv nf =>
        lt_of_le_of_ne (u v hv.2) (fun e => nf ((reverse s).off _ ((h.tetra i).2.1 hv.1) e))) common cf
  have dis : Disjoint ({x,y} : Set Space) S := by
    apply Set.disjoint_left.mpr
    intro w hw m
    have eq := s.on _ m.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact lx.ne eq
    · exact gy.ne eq.symm
  exact Set.disjoint_left.mp (separate h i small (fun _ hu => hu.1.1) dis) inz mem

theorem one_side (s : Section A F L b) {r : Fin n} (hr : F ⊆ t r) (i : Fin n) :
    Below L b (t i) ∨ Below (-L) (-b) (t i) := by
  by_cases a : Below L b (t i)
  · exact .inl a
  unfold Below at a
  push_neg at a
  obtain ⟨y,hy,hg⟩ := a
  right
  intro x hx
  exact neg_le_neg (le_of_not_gt (fun hl => no_straddle h s hr i hx hy hl hg))

/-- At most one tetrahedron on a given side can contain the entire
triangle. A Radon partition of five vertices would otherwise give
an improper intersection. -/
theorem owner_unique_at (size : F.card = 3) (on : ∀ v ∈ F, L v = b)
    {i j : Fin n} (mi : F ⊆ t i) (mj : F ⊆ t j)
    (lt : ∀ x ∈ t i ∪ t j, x ∉ (F : Set Space) → L x < b) : i = j := by
  by_contra ne
  have eq : t i ∩ t j = F := by
    have proper : (t i ∩ t j) ⊂ t i := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.inter_subset_left, fun e => ne (h.distinct ?_)⟩
      apply Finset.eq_of_subset_of_card_le
      · exact e ▸ (show t i ∩ t j ⊆ t j from Finset.inter_subset_right)
      · rw [(h.tetra j).1, (h.tetra i).1]
    have lt := Finset.card_lt_card proper
    rw [(h.tetra i).1] at lt
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter mi mj)
      (by rw [size]; omega)).symm
  let T := t i ∪ t j
  have five : T.card = 5 := by
    have := Finset.card_union_add_card_inter (t i) (t j)
    rw [eq, (h.tetra i).1, (h.tetra j).1, size] at this
    unfold T
    omega
  let f : ↥T → Space := fun x => x
  have bad : ¬AffineIndependent ℝ f := by
    intro ind
    have sm := ind.card_le_finrank_succ
    rw [Fintype.card_coe, five] at sm
    have bound := (vectorSpan ℝ (Set.range f)).finrank_le
    rw [dim] at bound
    omega
  obtain ⟨I,z,hU,hV⟩ := Convex.radon_partition bad
  let U := f '' I
  let V := f '' Iᶜ
  have us : U ⊆ ↑T := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have vs : V ⊆ ↑T := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy (show y ∈ I by rw [show y = x from Subtype.ext e]; exact hx)
  have inf : z ∈ convexHull ℝ (F : Set Space) := by
    by_cases left : U ⊆ ↑F
    · exact convexHull_mono left hU
    by_cases right : V ⊆ ↑F
    · exact convexHull_mono right hV
    obtain ⟨u,hu,nu⟩ := Set.not_subset.mp left
    obtain ⟨v,hv,nv⟩ := Set.not_subset.mp right
    have only {k : Fin n} (sub : F ⊆ t k) {x y : Space}
        (hx : x ∈ t k) (hy : y ∈ t k) (nx : x ∉ F) (ny : y ∉ F) : x = y := by
      obtain ⟨_,_,e⟩ := single_tip (h.tetra k).1 size sub
      rw [e] at hx hy
      exact ((Finset.mem_insert.mp hx).resolve_right nx).trans
        ((Finset.mem_insert.mp hy).resolve_right ny).symm
    have restrictU {k l : Fin n} (mk : F ⊆ t k) (ml : F ⊆ t l)
        (cover : T = t k ∪ t l) (hk : u ∈ t k) :
        U ⊆ ↑(t k) ∧ V ⊆ ↑(t l) := by
      have diff : u ≠ v := by rintro rfl; exact Set.disjoint_left.mp dis hu hv
      have hl : v ∈ t l := by
        have hv' := vs hv
        rw [cover] at hv'
        exact (Finset.mem_union.mp hv').resolve_left (fun a => diff (only mk hk a nu nv))
      constructor
      · intro x hx
        have hx' := us hx
        rw [cover] at hx'
        rcases Finset.mem_union.mp hx' with a | a
        · exact a
        by_cases nx : x ∈ F
        · exact mk nx
        exact (Set.disjoint_left.mp dis hx (by rw [only ml a hl nx nv]; exact hv)).elim
      · intro x hx
        have hx' := vs hx
        rw [cover] at hx'
        rcases Finset.mem_union.mp hx' with a | a
        · by_cases nx : x ∈ F
          · exact ml nx
          exact (Set.disjoint_left.mp dis (show x ∈ U by rw [only mk a hk nx nu]; exact hu) hx).elim
        exact a
    rw [← eq, Finset.coe_inter, ← h.meets i j]
    rcases Finset.mem_union.mp (us hu) with w | w
    · obtain ⟨a,d⟩ := restrictU mi mj rfl w
      exact ⟨convexHull_mono a hU,convexHull_mono d hV⟩
    · obtain ⟨a,d⟩ := restrictU mj mi (Finset.union_comm _ _) w
      exact ⟨convexHull_mono d hV,convexHull_mono a hU⟩
  have a := exposed_restrict (D := U) L b on (fun x hx => lt x (us hx)) hU inf
  have d := exposed_restrict (D := V) L b on (fun x hx => lt x (vs hx)) hV inf
  exact Set.disjoint_left.mp (separate h i (fun _ hx => mi hx.2)
    (fun _ hx => mi hx.2) (dis.mono Set.inter_subset_left Set.inter_subset_left)) a d

theorem owner_unique (s : Section A F L b) {i j : Fin n}
    (mi : F ⊆ t i) (mj : F ⊆ t j) (li : Below L b (t i)) (lj : Below L b (t j)) :
    i = j := by
  apply owner_unique_at h s.size s.on mi mj
  intro x hx nf
  rcases Finset.mem_union.mp hx with a | a
  · exact lt_of_le_of_ne (li _ a) (fun e => nf (s.off _ ((h.tetra i).2.1 a) e))
  · exact lt_of_le_of_ne (lj _ a) (fun e => nf (s.off _ ((h.tetra j).2.1 a) e))

theorem crossing_owners (s : Section A F L b) {r : Fin n} (hr : F ⊆ t r)
    {i j : Fin n} (adj : (t i ∩ t j).card = 3)
    (diff : Below L b (t i) ≠ Below L b (t j)) : F ⊆ t i ∧ F ⊆ t j := by
  have rev {x : Fin n} (a : ¬Below L b (t x)) : Below (-L) (-b) (t x) :=
    (one_side h s hr x).resolve_left a
  have sub : t i ∩ t j ⊆ F := by
    intro x hx
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hx
    apply s.off x ((h.tetra i).2.1 hi)
    by_cases left : Below L b (t i)
    · have right : ¬Below L b (t j) := fun u => diff (propext (iff_of_true left u))
      exact le_antisymm (left _ hi) (neg_le_neg_iff.mp (rev right x hj))
    have right : Below L b (t j) := by
      by_contra u
      exact diff (propext (iff_of_false left u))
    exact le_antisymm (right _ hj) (neg_le_neg_iff.mp (rev left x hi))
  have e := Finset.eq_of_subset_of_card_le sub (by rw [s.size,adj])
  exact ⟨by rw [← e]; exact Finset.inter_subset_left,by rw [← e]; exact Finset.inter_subset_right⟩

theorem unique_crossing (s : Section A F L b) {r : Fin n} (hr : F ⊆ t r)
    {i j k l : Fin n} (a : (t i ∩ t j).card = 3) (d : (t k ∩ t l).card = 3)
    (ij : Below L b (t i) ≠ Below L b (t j))
    (kl : Below L b (t k) ≠ Below L b (t l)) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  obtain ⟨mi,mj⟩ := crossing_owners h s hr a ij
  obtain ⟨mk,ml⟩ := crossing_owners h s hr d kl
  have split {x y : Fin n} (e : Below L b (t x) ≠ Below L b (t y)) :
      Below L b (t x) ∧ Below (-L) (-b) (t y) ∨
      Below (-L) (-b) (t x) ∧ Below L b (t y) := by
    by_cases p : Below L b (t x)
    · exact .inl ⟨p, (one_side h s hr y).resolve_left
        (fun q => e (propext (iff_of_true p q)))⟩
    exact .inr ⟨(one_side h s hr x).resolve_left p, by
      by_contra q; exact e (propext (iff_of_false p q))⟩
  rcases split ij with ⟨u,v⟩|⟨u,v⟩ <;> rcases split kl with ⟨w,z⟩|⟨w,z⟩
  · exact .inl ⟨owner_unique h s mi mk u w, owner_unique h (reverse s) mj ml v z⟩
  · exact .inr ⟨owner_unique h s mi ml u z, owner_unique h (reverse s) mj mk v w⟩
  · exact .inr ⟨owner_unique h (reverse s) mi ml u z, owner_unique h s mj mk v w⟩
  · exact .inl ⟨owner_unique h (reverse s) mi mk u w, owner_unique h s mj ml v z⟩

omit h in
lemma between (u : Fin n → Prop) (i j : Fin n) (le : i.val ≤ j.val) (ne : u i ≠ u j) :
    ∃ k l : Fin n, i.val ≤ k.val ∧ k.val+1 = l.val ∧ l.val ≤ j.val ∧ u k ≠ u l := by
  let Q := fun v : ℕ => ∃ x : Fin n, x.val = v ∧ i.val ≤ v ∧ u i ≠ u x
  have ex : ∃ v, Q v := ⟨j.val, j, rfl, le, ne⟩
  obtain ⟨l,eq,ll,nl⟩ := Nat.find_spec ex
  have b := Nat.find_min' ex (show Q j.val from ⟨j,rfl,le,ne⟩)
  have ii : i.val ≠ l.val := fun e => nl (congrArg u (Fin.ext e))
  let k : Fin n := ⟨l.val-1,by omega⟩
  have kk : k.val = l.val-1 := rfl
  have w : u i = u k := by
    by_contra e
    exact Nat.find_min ex (show k.val < Nat.find ex by omega) ⟨k,rfl,by omega,e⟩
  exact ⟨k,l,by omega,by omega,by omega,fun e => nl (w.trans e)⟩

lemma step_inter (i j : Fin n) (e : i.val+1 = j.val) : (t i ∩ t j).card = 3 := by
  simpa only [Finset.filter_mem_eq_inter] using h.follows i j e

theorem endpoints (v : IsVertexSet A) (s : Section A F L b)
    {r : Fin n} (hr : F ⊆ t r) (i j : Fin n) (start : i.val = 0)
    (last : j.val+1 = n) : Below L b (t i) ≠ Below L b (t j) := by
  let u := fun a => Below L b (t a)
  have alt : ∃ z, u i ≠ u z := by
    by_cases lo : u i
    · obtain ⟨x,hx,gt⟩ := s.high
      obtain ⟨z,hz⟩ := vertices_used v h hx
      exact ⟨z,fun e => not_le_of_gt gt ((show u z from e ▸ lo) x hz)⟩
    obtain ⟨x,hx,lt⟩ := s.low
    obtain ⟨z,hz⟩ := vertices_used v h hx
    have lz : u z := (one_side h s hr z).resolve_right
      (fun a => not_le_of_gt lt (neg_le_neg_iff.mp (a _ hz)))
    exact ⟨z,fun e => lo (e.symm ▸ lz)⟩
  intro e
  obtain ⟨z,hz⟩ := alt
  obtain ⟨a,c,_,ac,cz,ne⟩ := between u i z (by omega) hz
  obtain ⟨d,g,zd,dg,_,ng⟩ := between u z j (by omega) (fun f => hz (e.trans f.symm))
  rcases unique_crossing h s hr (step_inter h a c ac) (step_inter h d g dg) ne ng with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem no_cycle (v : IsVertexSet A) (s : Section A F L b)
    {r : Fin n} (hr : F ⊆ t r) (large : 3 ≤ n) (i j : Fin n) (start : i.val = 0)
    (last : j.val+1 = n) : (t i ∩ t j).card ≠ 3 := by
  intro close
  have e := endpoints h v s hr i j start last
  obtain ⟨a,c,_,ac,_,ne⟩ := between (fun z => Below L b (t z)) i j (by omega) e
  rcases unique_crossing h s hr (step_inter h a c ac) close ne e with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

#print axioms separate
#print axioms no_straddle
#print axioms one_side
#print axioms owner_unique_at
#print axioms owner_unique
#print axioms crossing_owners
#print axioms unique_crossing
#print axioms endpoints
#print axioms no_cycle
end PolytopeGeometry.RetainedSection
