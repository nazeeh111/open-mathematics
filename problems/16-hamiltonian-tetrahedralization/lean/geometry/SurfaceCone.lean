import PolytopeCone

/-!
Straight cones over a supported surface. Base triangles may lie in
different planes, and many may lie in any one supporting plane.
All solid conclusions use the same real-space mesh predicate as
the unrestricted problem in PolytopeGeometry.
-/

noncomputable section
open Set
namespace PolytopeGeometry

variable {I : Type}

/-- A finite halfspace description of the hull. Redundancies are allowed. -/
structure HullRows (A : Finset Space) (I : Type) where
  h : I → Space →ₗ[ℝ] ℝ
  b : I → ℝ
  describes : ∀ x, x ∈ convexHull ℝ (A : Set Space) ↔ ∀ i, h i x ≤ b i

variable {A : Finset Space} {p : Space} {n : ℕ} {t : Fin n → Finset Space}

/-- A triangulation of all tight sets of rows missing p, ordered across
    edges. The coverage and intersection requirements concern only the
    two-dimensional surface. -/
structure SupportedPath (A : Finset Space) (p : Space) (R : HullRows A I)
    {n : ℕ} (t : Fin n → Finset Space) : Prop where
  positive : 0 < n
  distinct : Function.Injective t
  member : p ∈ A
  triangles : ∀ j, (t j).card = 3 ∧ t j ⊆ A
  supports : ∀ j, ∃ i, R.h i p < R.b i ∧
    (∀ x ∈ t j, R.h i x = R.b i) ∧
    {x | R.h i x = R.b i} ⊆ (affineSpan ℝ (t j : Set Space) : Set Space)
  covers : ∀ i, R.h i p < R.b i → ∀ x ∈ convexHull ℝ (A : Set Space),
    R.h i x = R.b i → ∃ j, x ∈ convexHull ℝ (t j : Set Space)
  meets : ∀ i j, convexHull ℝ (t i : Set Space) ∩ convexHull ℝ (t j : Set Space) =
    convexHull ℝ ((t i : Set Space) ∩ (t j : Set Space))
  follows : ∀ i j, i.val + 1 = j.val → (t i ∩ t j).card = 2

/-- A nonzero direction from a hull point increases at least one row.
    Otherwise that direction defines an infinite ray inside a finite hull. -/
theorem increasing_row (R : HullRows A I) (hp : p ∈ A) {z : Space} (ne : z ≠ p) :
    ∃ i, R.h i p < R.h i z := by
  classical
  have hcoord : ∃ i, z i ≠ p i := by
    by_contra h
    exact ne (funext fun i => Classical.byContradiction fun ni => h ⟨i, ni⟩)
  obtain ⟨k, hk⟩ := hcoord
  have law : ∃ L : Space →ₗ[ℝ] ℝ, L p < L z := by
    let ev : Space →ₗ[ℝ] ℝ := LinearMap.proj k
    rcases lt_or_gt_of_ne hk with lt | gt
    · refine ⟨-ev, ?_⟩
      exact neg_lt_neg lt
    · exact ⟨ev, gt⟩
  obtain ⟨L, strict⟩ := law
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image A L ⟨p, hp⟩
  have bd : convexHull ℝ (A : Set Space) ⊆ {w | L w ≤ L v} :=
    convexHull_min (fun w hw => hmax w hw) (convex_halfSpace_le L.isLinear (L v))
  by_contra no
  let k' := (L v + 1 - L p)/(L z - L p)
  have pos : 0 < k' := div_pos (by linarith [hmax p hp]) (by linarith)
  have mem : p + k' • (z - p) ∈ convexHull ℝ (A : Set Space) := by
    apply (R.describes _).mpr
    intro i
    have weak : R.h i z ≤ R.h i p := le_of_not_gt (fun gt => no ⟨i, gt⟩)
    have hpi := (R.describes p).mp (subset_convexHull ℝ _ hp) i
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    exact le_trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr weak))) hpi
  have bad : L (p + k' • (z - p)) ≤ L v := bd mem
  rw [map_add, map_smul, map_sub, smul_eq_mul] at bad
  have nz := sub_ne_zero.mpr strict.ne'
  dsimp only [k'] at bad
  rw [div_mul_cancel₀ _ nz] at bad
  linarith

/-- A minimizing positive exit ratio reaches an actual supporting face
    missing the apex. All points on the hull, including boundary rays, are
    handled directly. -/
theorem supported_exit [Fintype I] (R : HullRows A I) (hp : p ∈ A) {z : Space}
    (hz : z ∈ convexHull ℝ (A : Set Space)) (ne : z ≠ p) :
    ∃ i y, R.h i p < R.b i ∧ y ∈ convexHull ℝ (A : Set Space) ∧
      R.h i y = R.b i ∧ z ∈ segment ℝ p y := by
  classical
  let J := Finset.univ.filter fun i => R.h i p < R.h i z
  let ratio := fun i => (R.b i - R.h i p) / (R.h i z - R.h i p)
  obtain ⟨j, hj⟩ := increasing_row R hp ne
  have jne : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image J ratio jne
  have rise : R.h i p < R.h i z := (Finset.mem_filter.mp hi).2
  have hzi := (R.describes _).mp hz i
  have main := lt_of_lt_of_le rise hzi
  let r := ratio i
  have step : 0 < R.h i z - R.h i p := sub_pos.mpr rise
  have large : 1 ≤ r := by
    apply (le_div_iff₀ step).mpr
    linarith
  have pos : 0 < r := lt_of_lt_of_le zero_lt_one large
  let y := p + r • (z - p)
  have eval (k : I) : R.h k y = R.h k p + r * (R.h k z - R.h k p) := by
    simp [y, smul_eq_mul]
  refine ⟨i, y, main, ?_, ?_, ?_⟩
  · apply (R.describes y).mpr
    intro k
    rw [eval]
    by_cases h : R.h k p < R.h k z
    · have low : r ≤ ratio k :=
        least k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have step' := (le_div_iff₀ (sub_pos.mpr h)).mp low
      linarith
    · have hpk := (R.describes _).mp (subset_convexHull ℝ _ hp) k
      exact le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr (le_of_not_gt h)))) hpk
  · rw [eval]
    dsimp only [r, ratio]
    rw [div_mul_cancel₀ _ step.ne']
    ring
  · have le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ large
    refine ⟨1-r⁻¹, r⁻¹, sub_nonneg.mpr le, (inv_pos.mpr pos).le, by ring, ?_⟩
    dsimp only [y]
    rw [sub_smul, one_smul, smul_add, smul_smul, inv_mul_cancel₀ pos.ne', one_smul]
    rw [← add_assoc, sub_add_cancel, add_comm, sub_add_cancel]

/-- The coefficient of a point on a supporting face is no larger
    than that in any representation from the same apex by a point
    on the inside of this support. -/
theorem weight_bound {x y : Space} {a b c d : ℝ} {L : Space →ₗ[ℝ] ℝ}
    (hp : L p < L x) (hy : L y ≤ L x) (hd : 0 ≤ d)
    (ab : a+b = 1) (cd : c+d = 1) (eq : a • p + b • x = c • p + d • y) :
    b ≤ d := by
  have h := congrArg L eq
  simp only [map_add, map_smul, smul_eq_mul] at h
  have bound : b * (L x - L p) ≤ d * (L x - L p) := by
    rw [show a = 1-b by linarith, show c = 1-d by linarith] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hy hd]
  exact le_of_mul_le_mul_right bound (sub_pos.mpr hp)

/-- Different supports suffice for proper intersections of two cones. -/
theorem supported_meet {T U : Set Space} (L K : Space →ₗ[ℝ] ℝ)
    (hT : T.Nonempty) (hU : U.Nonempty)
    (lt : ∀ x ∈ convexHull ℝ T, L p < L x)
    (rt : ∀ y ∈ convexHull ℝ U, K p < K y)
    (opp : ∀ x ∈ convexHull ℝ T, ∀ y ∈ convexHull ℝ U, L y ≤ L x ∧ K x ≤ K y)
    (meet : convexHull ℝ T ∩ convexHull ℝ U = convexHull ℝ (T ∩ U)) :
    convexHull ℝ (insert p T) ∩ convexHull ℝ (insert p U) =
      convexHull ℝ (insert p (T ∩ U)) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzT, hzU⟩
    rw [convexHull_insert hT] at hzT
    rw [convexHull_insert hU] at hzU
    obtain ⟨p₁, hp₁, x, hx, a, b, ha, hb, hab, eq⟩ := mem_convexJoin.mp hzT
    obtain ⟨p₂, hp₂, y, hy, c, d, hc, hd, hcd, eq'⟩ := mem_convexJoin.mp hzU
    have : p₁ = p := hp₁
    subst p₁
    have : p₂ = p := hp₂
    subst p₂
    obtain ⟨left, right⟩ := opp x hx y hy
    have e := eq.trans eq'.symm
    have h : b = d := le_antisymm
      (weight_bound (lt x hx) left hd hab hcd e)
      (weight_bound (rt y hy) right hb hcd hab e.symm)
    have h' : a = c := by linarith
    subst c
    subst d
    have hp : p ∈ convexHull ℝ (insert p (T ∩ U)) :=
      subset_convexHull ℝ _ (Set.mem_insert _ _)
    by_cases zero : b = 0
    · have one : a = 1 := by linarith
      have same : p = z := by simpa [zero, one] using eq
      exact same ▸ hp
    · have same : x = y := smul_right_injective Space zero (add_left_cancel e)
      have inBoth : x ∈ convexHull ℝ (T ∩ U) := by
        rw [← meet]
        exact ⟨hx, same.symm ▸ hy⟩
      have hx' := convexHull_mono (Set.subset_insert p (T ∩ U)) inBoth
      exact (convex_convexHull ℝ _).segment_subset hp hx' ⟨a, b, ha, hb, hab, eq⟩
  · exact Set.subset_inter (convexHull_mono (Set.insert_subset_insert Set.inter_subset_left))
      (convexHull_mono (Set.insert_subset_insert Set.inter_subset_right))

/-- A supported triangle path in a finite halfspace representation gives
    a Hamiltonian tetrahedralization of the entire three-dimensional hull. -/
theorem cone_supported_path [Fintype I] (R : HullRows A I) (base : SupportedPath A p R t) :
    HamiltonianMesh A (fun i => insert p (t i)) := by
  classical
  have nin (i : Fin n) : p ∉ t i := by
    obtain ⟨j, lt, tight, _⟩ := base.supports i
    exact fun h => lt.ne (tight p h)
  have nonempty (i : Fin n) : (t i : Set Space).Nonempty := by
    have card := (base.triangles i).1
    exact Finset.card_pos.mp (show 0 < (t i).card by omega)
  have inside (i : Fin n) : convexHull ℝ (t i : Set Space) ⊆ convexHull ℝ (A : Set Space) :=
    convexHull_mono (show (t i : Set Space) ⊆ A from (base.triangles i).2)
  have sub (i : Fin n) : insert p (t i) ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨base.member, (base.triangles i).2⟩
  have common (i j : Fin n) : insert p (t i) ∩ insert p (t j) = insert p (t i ∩ t j) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    tauto
  constructor
  · exact base.positive
  · intro i j eq
    apply base.distinct
    simpa [nin] using congrArg (fun s : Finset Space => s.erase p) eq
  · intro i
    obtain ⟨k, off, tight, spans⟩ := base.supports i
    refine ⟨by simp [nin, (base.triangles i).1], sub i, ?_⟩
    rw [Finset.coe_insert]
    exact cone_span (R.h k) (R.b k) off.ne (nonempty i) tight spans
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun i =>
        convexHull_mono (show (↑(insert p (t i) : Finset Space) : Set Space) ⊆ A from sub i)
    intro z hz
    apply Set.mem_iUnion.mpr
    by_cases he : z = p
    · subst z
      exact ⟨⟨0, base.positive⟩, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩
    obtain ⟨i, y, strict, mem, tight, line⟩ := supported_exit R base.member hz he
    obtain ⟨j, hy⟩ := base.covers i strict y mem tight
    refine ⟨j, ?_⟩
    rw [Finset.coe_insert]
    have hp := subset_convexHull ℝ (insert p (t j : Set Space)) (Set.mem_insert _ _)
    have hy' := convexHull_mono (Set.subset_insert p (t j : Set Space)) hy
    exact (convex_convexHull ℝ _).segment_subset hp hy' line
  · intro i j
    have eq := congrArg (fun s : Finset Space => (s : Set Space)) (common i j)
    simp only [Finset.coe_inter, Finset.coe_insert] at eq ⊢
    rw [eq]
    obtain ⟨a, ha, fa, _⟩ := base.supports i
    obtain ⟨b, hb, fb, _⟩ := base.supports j
    have sa : convexHull ℝ (t i : Set Space) ⊆ {x | R.h a x = R.b a} :=
      convexHull_min fa (convex_hyperplane (R.h a).isLinear (R.b a))
    have sb : convexHull ℝ (t j : Set Space) ⊆ {x | R.h b x = R.b b} :=
      convexHull_min fb (convex_hyperplane (R.h b).isLinear (R.b b))
    refine supported_meet (R.h a) (R.h b) (nonempty i) (nonempty j) ?_ ?_ ?_ (base.meets i j)
    · intro x hx
      rw [show R.h a x = R.b a from sa hx]
      exact ha
    · intro y hy
      rw [show R.h b y = R.b b from sb hy]
      exact hb
    · intro x hx y hy
      rw [show R.h a x = R.b a from sa hx, show R.h b y = R.b b from sb hy]
      exact ⟨(R.describes _).mp (inside j hy) a, (R.describes _).mp (inside i hx) b⟩
  · intro i j hij
    change ((insert p (t i)).filter (· ∈ insert p (t j))).card = 3
    rw [Finset.filter_mem_eq_inter, common]
    simp [nin, base.follows i j hij]

#print axioms increasing_row
#print axioms supported_exit
#print axioms weight_bound
#print axioms supported_meet
#print axioms cone_supported_path
end PolytopeGeometry
