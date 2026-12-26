import RetainedSection

/-!
A separating surface consisting of two retained triangles meeting along
a common edge. The apex is the origin. The two linear forms are chosen
so that the smaller of the two sectors is the nonnegative one.
-/

noncomputable section
open Set Module
open scoped Classical
namespace PolytopeGeometry.HingedSection
open RetainedSection
set_option maxHeartbeats 900000

abbrev Form := Space →ₗ[ℝ] ℝ

/-- One closed half of a plane cuts out precisely the indicated triangle.
The full plane can cut through many other cells. -/
structure Wing (A F : Finset Space) (L R : Form) : Prop where
  size : F.card = 3
  on : ∀ x ∈ F, L x = 0
  side : ∀ x ∈ F, 0 ≤ R x
  vertex : ∃ x ∈ F, 0 < R x
  cut : ∀ z ∈ convexHull ℝ (A : Set Space), L z = 0 → 0 ≤ R z →
    z ∈ convexHull ℝ (F : Set Space)

variable {n : ℕ} {A F G : Finset Space}
  {t : Fin n → Finset Space} {L R : Form}

def Inside (L R : Form) (S : Finset Space) : Prop :=
  ∀ x ∈ S, 0 ≤ L x ∧ 0 ≤ R x

theorem swap {S : Finset Space} : Inside R L S ↔ Inside L R S :=
  ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩

theorem corner (a : IsVertexSet A) (w : Wing A F L R) (f : F ⊆ A)
    {x : Space} (hx : x ∈ A) (e : L x = 0) (s : 0 ≤ R x) : x ∈ F := by
  by_contra no
  have k := w.cut x (subset_convexHull ℝ _ hx) e s
  apply a.2 x hx
  refine convexHull_mono ?_ k
  intro y hy
  exact ⟨f hy, fun eq => no (Set.mem_singleton_iff.mp eq ▸ hy)⟩

variable (h : HamiltonianMesh A t)
include h

lemma basis_exists (i : Fin n) : ∃ B : AffineBasis ↥(t i) ℝ Space,
    ∀ v, B v = v.val := by
  let f : ↥(t i) → Space := fun x => x
  have ran : Set.range f = (t i : Set Space) := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.2, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have total : affineSpan ℝ (Set.range f) = ⊤ := by rw [ran, (h.tetra i).2.2]
  have card : Fintype.card ↥(t i) = 3+1 := by rw [Fintype.card_coe, (h.tetra i).1]
  have ind : AffineIndependent ℝ f := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ f card, ← direction_affineSpan,
      total, AffineSubspace.direction_top, finrank_top, dim]
  exact ⟨⟨f,ind,total⟩,fun _ => rfl⟩

lemma off_plane (i : Fin n) (w : ∃ v, 0 < L v) : ∃ x ∈ t i, L x ≠ 0 := by
  by_contra! flat
  obtain ⟨v,hv⟩ := w
  obtain ⟨B,b⟩ := basis_exists h i
  apply hv.ne'
  calc
    L v = L (∑ u, B.coord u v • B u) := by rw [B.linear_combination_coord_eq_self]
    _ = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro u _
      rw [map_smul, b, flat u.val u.property, smul_zero]

lemma intersection_face (i r : Fin n) {S : Finset Space} (sub : S ⊆ t r) {z : Space}
    (hi : z ∈ convexHull ℝ (t i : Set Space))
    (hz : z ∈ convexHull ℝ (S : Set Space)) :
    z ∈ convexHull ℝ ((t i : Set Space) ∩ (S : Set Space)) := by
  obtain ⟨B,b⟩ := basis_exists h r
  have ind : AffineIndependent ℝ ((↑) : ↥(t r) → Space) := by
    rw [show ((↑) : ↥(t r) → Space) = B from funext (fun u => (b u).symm)]
    exact B.ind'
  have k : z ∈ convexHull ℝ ((t i ∩ t r : Finset Space) : Set Space) := by
    rw [Finset.coe_inter, ← h.meets i r]
    exact ⟨hi,convexHull_mono (Finset.coe_subset.mpr sub) hz⟩
  have u := ind.convexHull_inter (show t i ∩ t r ⊆ t r from Finset.inter_subset_right) sub
  rw [Finset.coe_inter, Set.inter_assoc, Set.inter_eq_self_of_subset_right
    (Finset.coe_subset.mpr sub)] at u
  rw [u]
  rw [Finset.coe_inter] at k
  exact ⟨k,hz⟩

/-- A strict convex combination with positive weight at x cannot be in
a face of the mesh missing x, even if that face belongs to another cell. -/
theorem keep_corner (i r : Fin n) {x y : Space} {S : Finset Space}
    (sub : S ⊆ t r) (hx : x ∈ t i) (hy : y ∈ convexHull ℝ (t i : Set Space))
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1)
    (hz : AffineMap.lineMap x y s ∈ convexHull ℝ (S : Set Space)) : x ∈ S := by
  by_contra no
  obtain ⟨B,b⟩ := basis_exists h i
  let u : ↥(t i) := ⟨x,hx⟩
  have ran : Set.range B = (t i : Set Space) := by
    ext v
    constructor
    · rintro ⟨v,rfl⟩
      rw [b]
      exact v.2
    · intro hv
      exact ⟨⟨v,hv⟩, b _⟩
  have sign : 0 ≤ B.coord u y := by
    rw [← ran, B.convexHull_eq_nonneg_coord] at hy
    exact hy u
  have hi : AffineMap.lineMap x y s ∈ convexHull ℝ (t i : Set Space) :=
    (convex_convexHull ℝ _).mapsTo_lineMap (subset_convexHull ℝ _ hx) hy ⟨s0,s1.le⟩
  have both := intersection_face h i r sub hi hz
  have zero : B.coord u (AffineMap.lineMap x y s) = 0 := by
    have sub' : ((t i : Set Space) ∩ (S : Set Space)) ⊆
        B.coord u ⁻¹' ({0} : Set ℝ) := by
      intro z h'
      let v : ↥(t i) := ⟨z,h'.1⟩
      have diff : u ≠ v := fun e => no ((show z = x from congrArg Subtype.val e.symm) ▸ h'.2)
      change B.coord u z = 0
      exact (congrArg (B.coord u) (b v).symm).trans (B.coord_apply_ne diff)
    exact convexHull_min sub' ((convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage _) both
  have one : B.coord u x = 1 :=
    (congrArg (B.coord u) (b u).symm).trans (B.coord_apply_eq u)
  rw [AffineMap.apply_lineMap, one, AffineMap.lineMap_apply_module,
    smul_eq_mul, smul_eq_mul, mul_one] at zero
  exact (add_pos_of_pos_of_nonneg (sub_pos.mpr s1) (mul_nonneg s0 sign)).ne' zero

lemma no_piercing (w : Wing A F L R) {i r : Fin n} (f : F ⊆ t r)
    {x y : Space} (hx : x ∈ t i) (hy : y ∈ convexHull ℝ (t i : Set Space))
    (neg : L x < 0) (pos : 0 < L y)
    (sign : L x * R y ≤ R x * L y) : False := by
  let D := L y - L x
  have d : 0 < D := sub_pos.mpr (lt_trans neg pos)
  let s := -L x / D
  have lo : 0 ≤ s := (div_pos (neg_pos.mpr neg) d).le
  have hi : s < 1 := (div_lt_one d).mpr (by unfold D; linarith)
  let z := AffineMap.lineMap x y s
  have mem : z ∈ convexHull ℝ (A : Set Space) :=
    convexHull_mono (Finset.coe_subset.mpr (h.tetra i).2.1)
      ((convex_convexHull ℝ (t i : Set Space)).mapsTo_lineMap
        (subset_convexHull ℝ _ hx) hy ⟨lo,hi.le⟩)
  have eq (B : Form) : B z = (B x * L y - L x * B y) / D := by
    unfold z s
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp [d.ne']
    unfold D
    ring
  have first : L z = 0 := by rw [eq, sub_self, zero_div]
  have second : 0 ≤ R z := by rw [eq]; exact div_nonneg (sub_nonneg.mpr sign) d.le
  have inside := keep_corner h i r f hx hy lo hi (w.cut z mem first second)
  exact neg.ne (w.on x inside)

lemma first_nonneg (w : Wing A F L R) (u : Wing A G R L)
    {i r q : Fin n} (f : F ⊆ t r) (g : G ⊆ t q)
    {y : Space} (hy : y ∈ convexHull ℝ (t i : Set Space)) (l : 0 < L y) (d : 0 < R y)
    {x : Space} (hx : x ∈ t i) : 0 ≤ L x := by
  by_contra! neg
  rcases le_total (L x * R y) (R x * L y) with m | m
  · exact no_piercing h w f hx hy neg l m
  have rx : R x < 0 := lt_of_not_ge (fun v =>
    not_lt_of_ge (mul_nonneg v l.le) (lt_of_le_of_lt m (mul_neg_of_neg_of_pos neg d)))
  exact no_piercing h u g hx hy rx d m

/-- Every cell meeting the open sector is contained in the closed one. -/
theorem inside_of_point (w : Wing A F L R) (u : Wing A G R L)
    {i r q : Fin n} (f : F ⊆ t r) (g : G ⊆ t q)
    {y : Space} (hy : y ∈ convexHull ℝ (t i : Set Space)) (l : 0 < L y) (d : 0 < R y) :
    Inside L R (t i) := by
  intro x hx
  exact ⟨first_nonneg h w u f g hy l d hx, first_nonneg h u w g f hy d l hx⟩

omit h in
lemma mixed {S : Finset Space} (k : Inside L R S)
    {x y : Space} (a : x ∈ S) (b : y ∈ S) (l : 0 < L x) (r : 0 < R y) :
    ∃ z ∈ convexHull ℝ (S : Set Space), 0 < L z ∧ 0 < R z := by
  refine ⟨(1/2:ℝ) • x + (1/2:ℝ) • y, (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ a) (subset_convexHull ℝ _ b) (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · linarith [(k y b).1]
  · linarith [(k x a).2]

lemma enter (w : Wing A F L R) (u : Wing A G R L) {i j r q : Fin n}
    (f : F ⊆ t r) (g : G ⊆ t q) (a : Inside L R (t i)) (b : ¬Inside L R (t j)) :
    (∀ x ∈ t i ∩ t j, L x = 0) ∨ (∀ x ∈ t i ∩ t j, R x = 0) := by
  by_contra! no
  obtain ⟨⟨x,hx,nx⟩,y,hy,ny⟩ := no
  have k : Inside L R (t i ∩ t j) := fun z hz => a z (Finset.mem_inter.mp hz).1
  have l := lt_of_le_of_ne (k _ hx).1 nx.symm
  have d := lt_of_le_of_ne (k _ hy).2 ny.symm
  obtain ⟨z,hz,p,m⟩ := mixed k hx hy l d
  have incl : (t i ∩ t j : Finset Space) ⊆ t j := Finset.inter_subset_right
  exact b (inside_of_point h w u f g (convexHull_mono (Finset.coe_subset.mpr incl) hz) p m)

lemma across (v : IsVertexSet A) (w : Wing A F L R) (u : Wing A G R L)
    {i j r q : Fin n} (f : F ⊆ t r) (g : G ⊆ t q)
    (a : Inside L R (t i)) (b : ¬Inside L R (t j))
    (adj : (t i ∩ t j).card = 3) :
    t i ∩ t j = F ∨ t i ∩ t j = G := by
  rcases enter h w u f g a b with left | right
  · left
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [adj, w.size])
    intro x hx
    have mi := (Finset.mem_inter.mp hx).1
    exact corner v w (f.trans (h.tetra r).2.1) ((h.tetra i).2.1 mi) (left x hx) (a x mi).2
  · right
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [adj, u.size])
    intro x hx
    have mi := (Finset.mem_inter.mp hx).1
    exact corner v u (g.trans (h.tetra q).2.1) ((h.tetra i).2.1 mi) (right x hx) (a x mi).1

omit h in
lemma positive_mix {S : Finset Space} {x y : Space}
    (a : x ∈ S) (b : y ∈ S) (lx : 0 < L x) (ly : L y = 0) (ry : 0 < R y) :
    ∃ z ∈ convexHull ℝ (S : Set Space), 0 < L z ∧ 0 < R z := by
  let d := R y + (|R x| + 1)
  have t : 0 < |R x| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have p : 0 < d := add_pos ry t
  let v := R y / d
  let w := (|R x| + 1) / d
  have vp : 0 < v := div_pos ry p
  have wp : 0 < w := div_pos t p
  have add : v + w = 1 := by
    unfold v w
    rw [← add_div]
    exact div_self p.ne'
  refine ⟨v • x + w • y, (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ a) (subset_convexHull ℝ _ b) vp.le wp.le add, ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, ly, mul_zero, add_zero]
  refine ⟨mul_pos vp lx,?_⟩
  have k : 0 < R x + (|R x| + 1) := by linarith [neg_le_abs (R x)]
  have eq : v * R x + w * R y = v * (R x + (|R x| + 1)) := by
    unfold v w
    ring
  rw [eq]
  exact mul_pos vp k

lemma tip_ne (w : Wing A F L R) (u : Wing A G R L)
    {i : Fin n} (f : F ⊆ t i) {x : Space} (hx : x ∈ t i) (nf : x ∉ F) :
    L x ≠ 0 := by
  obtain ⟨y,_,hy⟩ := u.vertex
  obtain ⟨z,hz,nz⟩ := off_plane h i (L := L) ⟨y,hy⟩
  obtain ⟨v,_,eq⟩ := single_tip (h.tetra i).1 w.size f
  rw [eq] at hx hz
  have a := (Finset.mem_insert.mp hx).resolve_right nf
  have b := (Finset.mem_insert.mp hz).resolve_right (fun m => nz (w.on _ m))
  rwa [a,← b]

lemma tip_sign (w : Wing A F L R) (u : Wing A G R L)
    {i q : Fin n} (f : F ⊆ t i) (g : G ⊆ t q)
    {x : Space} (hx : x ∈ t i) (nf : x ∉ F) :
    Inside L R (t i) ↔ 0 < L x := by
  constructor
  · intro a
    exact lt_of_le_of_ne (a _ hx).1 (tip_ne h w u f hx nf).symm
  intro s
  obtain ⟨y,hy,ry⟩ := w.vertex
  obtain ⟨z,hz,l,r⟩ := positive_mix hx (f hy) s (w.on y hy) ry
  exact inside_of_point h w u f g hz l r

/-- On either side, a triangle in the cut has at most one owner. -/
lemma same_owner (w : Wing A F L R) (u : Wing A G R L)
    {i j q : Fin n} (g : G ⊆ t q) (fi : F ⊆ t i) (fj : F ⊆ t j)
    (eq : Inside L R (t i) = Inside L R (t j)) : i = j := by
  by_cases k : Inside L R (t i)
  · apply owner_unique_at h w.size (L := -L) (b := 0) (fun x hx => by simp [w.on x hx]) fi fj
    intro x hx nf
    change -L x < 0
    apply neg_lt_zero.mpr
    rcases Finset.mem_union.mp hx with a | a
    · exact (tip_sign h w u fi g a nf).mp k
    · exact (tip_sign h w u fj g a nf).mp (eq ▸ k)
  apply owner_unique_at h w.size w.on fi fj
  intro x hx nf
  rcases Finset.mem_union.mp hx with a | a
  · exact lt_of_le_of_ne (le_of_not_gt (fun p => k ((tip_sign h w u fi g a nf).mpr p)))
      (tip_ne h w u fi a nf)
  · exact lt_of_le_of_ne (le_of_not_gt (fun p => k (eq.symm ▸ (tip_sign h w u fj g a nf).mpr p)))
      (tip_ne h w u fj a nf)

/-- The face of a path step. Indices refer to the actual ordered cells. -/
def Step (t : Fin n → Finset Space) (i j : Fin n) (F : Finset Space) :=
  i.val + 1 = j.val ∧ t i ∩ t j = F

omit h in
lemma endpoints_of_step {i j : Fin n} (step : Step t i j F) :
    F ⊆ t i ∧ F ⊆ t j := by
  rw [← step.2]
  exact ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩

lemma changes (w : Wing A F L R) (u : Wing A G R L)
    {i j q : Fin n} (g : G ⊆ t q) (s : Step t i j F) :
    Inside L R (t i) ≠ Inside L R (t j) := by
  intro e
  obtain ⟨a,b⟩ := endpoints_of_step s
  have := same_owner h w u g a b e
  have := s.1
  omega

omit h in
lemma parity {X Y Z : Prop} (p : X ≠ Y) (q : Y ≠ Z) : X = Z := by
  by_cases y : Y
  · exact propext (iff_of_false (fun x => p (propext (iff_of_true x y)))
      (fun z => q (propext (iff_of_true y z))))
  exact propext (iff_of_true (by by_contra x; exact p (propext (iff_of_false x y)))
    (by by_contra z; exact q (propext (iff_of_false y z))))

lemma only_step (w : Wing A F L R) (u : Wing A G R L)
    {i j a b q : Fin n} (g : G ⊆ t q) (s : Step t i j F) (z : Step t a b F) :
    i = a := by
  obtain ⟨si,sj⟩ := endpoints_of_step s
  obtain ⟨za,zb⟩ := endpoints_of_step z
  by_cases eq : Inside L R (t i) = Inside L R (t a)
  · exact same_owner h w u g si za eq
  have ij := changes h w u g s
  have ab := changes h w u g z
  have ia : Inside L R (t i) = Inside L R (t b) := parity eq ab
  have ja : Inside L R (t j) = Inside L R (t a) := parity (Ne.symm ij) eq
  have := same_owner h w u g si zb ia
  have := same_owner h w u g sj za ja
  have := s.1
  have := z.1
  omega

omit h in
lemma two_changes (P : Fin n → Prop) {a b c d i j : Fin n}
    (start : i.val = 0) (last : j.val + 1 = n)
    (first : a.val + 1 = b.val) (second : c.val + 1 = d.val)
    (different : a ≠ c) (up : P a ≠ P b) (down : P c ≠ P d)
    (only : ∀ x y : Fin n, x.val + 1 = y.val → P x ≠ P y → x = a ∨ x = c) :
    P i = P j := by
  have run (x y : Fin n) (xy : x.val ≤ y.val) (left : ¬(x.val ≤ a.val ∧ a.val < y.val))
      (right : ¬(x.val ≤ c.val ∧ c.val < y.val)) : P x = P y := by
    by_contra ne
    obtain ⟨r,s,lo,step,hi,toggle⟩ := RetainedSection.between P x y xy ne
    rcases only r s step toggle with rfl|rfl <;> omega
  have chain {x y z w : Fin n} (a1 : P i = P x) (a2 : P y = P z) (a3 : P w = P j)
      (a4 : P x ≠ P y) (a5 : P z ≠ P w) : P i = P j := by
    rw [a1, ← a3]
    rw [a2] at a4
    exact parity a4 a5
  rcases le_total a.val c.val with m | m
  · exact chain (run i a (by omega) (by omega) (by omega))
      (run b c (by omega) (by omega) (by omega)) (run d j (by omega) (by omega) (by omega)) up down
  exact chain (run i c (by omega) (by omega) (by omega))
    (run d a (by omega) (by omega) (by omega)) (run b j (by omega) (by omega) (by omega)) down up

/-- If the path uses both triangles of the cut, its endpoints are on
the same side. No assumption on any other face of the old mesh is used. -/
theorem same_side (v : IsVertexSet A) (w : Wing A F L R) (u : Wing A G R L)
    {a b c d i j : Fin n} (first : Step t a b F) (second : Step t c d G)
    (start : i.val = 0) (last : j.val + 1 = n) :
    Inside L R (t i) = Inside L R (t j) := by
  have f := (endpoints_of_step first).1
  have g := (endpoints_of_step second).1
  have ne : a ≠ c := by
    intro ac
    have one := first.1
    have two := second.1
    have bd : b = d := by omega
    have FG : F = G := by rw [← first.2, ← second.2, ac, bd]
    obtain ⟨z,hz,gt⟩ := w.vertex
    exact gt.ne (u.on z (FG ▸ hz)).symm
  refine two_changes (fun e => Inside L R (t e)) start last first.1 second.1 ne
    (changes h w u g first) ?_ ?_
  · have ch := changes h u w f second
    intro e
    apply ch
    rw [propext (swap (L := L) (R := R) (S := t c)),
      propext (swap (L := L) (R := R) (S := t d))]
    exact e
  intro x y xy changed
  have eq : t x ∩ t y = F ∨ t x ∩ t y = G := by
    by_cases k : Inside L R (t x)
    · exact across h v w u f g k (fun p => changed (propext (iff_of_true k p))) (step_inter h x y xy)
    have m : Inside L R (t y) := by
      by_contra no
      exact changed (propext (iff_of_false k no))
    rw [Finset.inter_comm]
    exact across h v w u f g m k (by rw [Finset.inter_comm]; exact step_inter h x y xy)
  rcases eq with left|right
  · exact .inl (only_step h w u g ⟨xy,left⟩ first)
  exact .inr (only_step h u w f ⟨xy,right⟩ second)

/-- The relative interior of a boundary triangle lies in a supporting
plane. The supporting plane may also contain other vertices. -/
def Outer (A H : Finset Space) :=
  ∃ (B : Form) (b : ℝ), (∃ v, B v ≠ b) ∧ (∀ z ∈ H, B z = b) ∧ ∀ z ∈ A, B z ≤ b

/-- All faces except the two displayed ones are on the outer boundary.
The radial faces have distinct opposite corners. -/
structure Sector (A T F : Finset Space) : Prop where
  sub : F ⊆ T
  faces : ∃ H : Finset Space, H.card = 3 ∧ H ⊆ T ∧ F ≠ H ∧
    ∀ U : Finset Space, U.card = 3 → U ⊆ T → U ≠ F → U ≠ H → Outer A U

lemma affine_off (i : Fin n) {B : Form} {b : ℝ} (w : ∃ v, B v ≠ b) :
    ∃ x ∈ t i, B x ≠ b := by
  by_contra! flat
  obtain ⟨v,hv⟩ := w
  obtain ⟨C,c⟩ := basis_exists h i
  apply hv
  calc
    B v = B (∑ u, C.coord u v • C u) := by rw [C.linear_combination_coord_eq_self]
    _ = ∑ u, C.coord u v • b := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun u _ => by rw [map_smul, c, flat u.val u.property])
    _ = b := by rw [← Finset.sum_smul, C.sum_coord_apply_eq_one, one_smul]

lemma not_flat_tip {S : Finset Space} (size : S.card = 3)
    {B : Form} {b : ℝ} (w : ∃ v, B v ≠ b) (on : ∀ z ∈ S, B z = b)
    {i : Fin n} (a : S ⊆ t i) {x : Space} (hx : x ∈ t i) (no : x ∉ S) :
    B x ≠ b := by
  obtain ⟨z,hz,ne⟩ := affine_off h i w
  obtain ⟨v,_,e⟩ := single_tip (h.tetra i).1 size a
  rw [e] at hx hz
  have hx' := (Finset.mem_insert.mp hx).resolve_right no
  have hz' := (Finset.mem_insert.mp hz).resolve_right (fun m => ne (on _ m))
  rwa [hx',← hz']

lemma outer_unique {S : Finset Space} (size : S.card = 3) (out : Outer A S)
    {i j : Fin n} (a : S ⊆ t i) (b : S ⊆ t j) : i = j := by
  obtain ⟨B,c,w,on,bound⟩ := out
  apply owner_unique_at h size on a b
  intro x hx ns
  rcases Finset.mem_union.mp hx with m | m
  · exact lt_of_le_of_ne (bound x ((h.tetra i).2.1 m)) (not_flat_tip h size w on a m ns)
  exact lt_of_le_of_ne (bound x ((h.tetra j).2.1 m)) (not_flat_tip h size w on b m ns)

lemma exposed_in_cell {S : Finset Space} (size : S.card = 3) {i : Fin n} (a : S ⊆ t i) :
    ∃ (B : Form) (b : ℝ), (∃ v, B v ≠ b) ∧ (∀ z ∈ S, B z = b) ∧
      ∀ x ∈ t i, x ∉ (S : Set Space) → B x < b := by
  obtain ⟨C,c⟩ := basis_exists h i
  obtain ⟨v,no,eq⟩ := single_tip (h.tetra i).1 size a
  let u : ↥(t i) := ⟨v,by rw [eq]; simp⟩
  let f := C.coord u
  have val (z : Space) : f z = f.linear z + f 0 := by
    simpa using f.map_vadd (0 : Space) z
  have one : f v = 1 := (congrArg f (c u).symm).trans (C.coord_apply_eq u)
  rw [val] at one
  refine ⟨-f.linear, f 0, ⟨v,?_⟩,?_,?_⟩
  · change -(f.linear v) ≠ f 0
    linarith
  · intro z hz
    let k : ↥(t i) := ⟨z,a hz⟩
    have diff : u ≠ k := fun m => no ((show z = v from congrArg Subtype.val m.symm) ▸ hz)
    have zero : f z = 0 := (congrArg f (c k).symm).trans (C.coord_apply_ne diff)
    rw [val] at zero
    change -(f.linear z) = f 0
    linarith
  intro x hx nx
  rw [eq] at hx
  rw [(Finset.mem_insert.mp hx).resolve_right nx]
  change -(f.linear v) < f 0
  linarith

lemma third_impossible {S : Finset Space} (size : S.card = 3)
    {i j k : Fin n} (a : S ⊆ t i) (b : S ⊆ t j) (c : S ⊆ t k)
    (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  obtain ⟨B,d,w,on,strict⟩ := exposed_in_cell h size a
  have high {r : Fin n} (ir : i ≠ r) (s : S ⊆ t r)
      {x : Space} (m : x ∈ t r) (ns : x ∉ (S : Set Space)) : d < B x := by
    by_contra! no
    apply ir
    apply owner_unique_at h size on a s
    intro z hz nz
    rcases Finset.mem_union.mp hz with y | y
    · exact strict _ y nz
    obtain ⟨v,_,e⟩ := single_tip (h.tetra r).1 size s
    rw [e] at m y
    have eq : z = x := ((Finset.mem_insert.mp y).resolve_right nz).trans
      ((Finset.mem_insert.mp m).resolve_right ns).symm
    subst z
    exact lt_of_le_of_ne no (not_flat_tip h size w on s (e.symm ▸ m) ns)
  apply owner_unique_at h size (L := -B) (b := -d) (fun x hx => by simp [on x hx]) b c
  intro x hx ns
  rcases Finset.mem_union.mp hx with y | y
  · exact neg_lt_neg (high ij b y ns)
  exact neg_lt_neg (high ik c y ns)

/-- An interior visit to a sector must use both free triangles. -/
theorem forced {i : Fin n} (a : Sector A (t i) F) (lo : 0 < i.val) (hi : i.val + 1 < n) :
    ∃ x y, Step t x y F := by
  let r : Fin n := ⟨i.val-1,by omega⟩
  let q : Fin n := ⟨i.val+1,hi⟩
  have ri : r.val+1 = i.val := by dsimp [r]; omega
  have iq : i.val+1 = q.val := rfl
  obtain ⟨U,size,sub,_,bdry⟩ := a.faces
  have pair {j : Fin n} (ne : i ≠ j) (adj : (t i ∩ t j).card = 3) :
      t i ∩ t j = F ∨ U ⊆ t j := by
    by_cases f : t i ∩ t j = F
    · exact .inl f
    right
    by_cases s : t i ∩ t j = U
    · rw [← s]; exact Finset.inter_subset_right
    exact (ne (outer_unique h adj (bdry _ adj Finset.inter_subset_left f s)
      Finset.inter_subset_left Finset.inter_subset_right)).elim
  rcases pair (j := r) (by omega) (by rw [Finset.inter_comm]; exact step_inter h r i ri) with f|b
  · exact ⟨r,i,ri,(Finset.inter_comm _ _).trans f⟩
  rcases pair (j := q) (by omega) (step_inter h i q iq) with f|c
  · exact ⟨i,q,iq,f⟩
  have := third_impossible h size sub b c (by omega) (by omega)
  omega

/-- A pair of retained sectors on opposite arcs, both internal in
the path order, prevents endpoints on opposite sides of the cut. -/
theorem endpoints (v : IsVertexSet A) (w : Wing A F L R) (u : Wing A G R L)
    {r q i j : Fin n} (s : Sector A (t r) F) (z : Sector A (t q) G)
    (lr : 0 < r.val) (hr : r.val+1 < n) (lq : 0 < q.val) (hq : q.val+1 < n)
    (start : i.val = 0) (last : j.val+1 = n) : Inside L R (t i) = Inside L R (t j) := by
  obtain ⟨a,b,f⟩ := forced h s lr hr
  obtain ⟨c,d,g⟩ := forced h z lq hq
  exact same_side h v w u f g start last

#print axioms outer_unique
#print axioms third_impossible
#print axioms forced
#print axioms endpoints

#print axioms keep_corner
#print axioms inside_of_point
#print axioms across
#print axioms same_owner
#print axioms only_step
#print axioms same_side
end PolytopeGeometry.HingedSection
