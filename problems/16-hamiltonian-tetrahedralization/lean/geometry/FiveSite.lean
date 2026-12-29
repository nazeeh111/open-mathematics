import PolytopeGeometry
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
The two triangulations from a signed affine relation on five points.

A site of weight zero stays in every cell. In particular, this includes
the cone on a quadrilateral as well as a genuine triangular bipyramid.
All intersections and coverage statements are about real convex hulls.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.FiveSite

abbrev Site := Fin 5
abbrev Points := Site → Space
abbrev Mass := Site → ℝ

def vertices (P : Points) := Finset.univ.image P

/-- The four labels other than i, realized in space. -/
def cell (P : Points) (i : Site) := (Finset.univ.erase i).image P

structure Relation (P : Points) (w : Mass) : Prop where
  full : affineSpan ℝ (range P) = ⊤
  total : ∑ i, w i = 0
  balance : ∑ i, w i • P i = 0

structure Weights (P : Points) (x : Space) (u : Mass) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  total : ∑ i, u i = 1
  point : ∑ i, u i • P i = x

variable {P : Points} {w u v : Mass} {x : Space} {i j : Site}

theorem coe_vertices (P : Points) : (vertices P : Set Space) = range P := by
  rw [vertices, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem cell_subset (P : Points) (i : Site) : cell P i ⊆ vertices P := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image_of_mem P (Finset.mem_univ j)

theorem cell_mem (hp : Function.Injective P) : P i ∈ cell P j ↔ i ≠ j := by
  rw [cell, hp.mem_finset_image, Finset.mem_erase, and_iff_left (Finset.mem_univ _)]

theorem cell_card (hp : Function.Injective P) (i : Site) : (cell P i).card = 4 := by
  rw [cell, Finset.card_image_of_injective _ hp, Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

theorem cell_inter_card (hp : Function.Injective P) (ne : i ≠ j) :
    (cell P i ∩ cell P j).card = 3 := by
  have e : (Finset.univ.erase i) ∩ (Finset.univ.erase j) = (Finset.univ.erase i).erase j := by
    ext k
    simp [and_comm]
  rw [cell, cell, ← Finset.image_inter _ _ hp, Finset.card_image_of_injective _ hp, e,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

theorem cell_injective (hp : Function.Injective P) : Function.Injective (cell P) := by
  intro i j h
  by_contra ne
  have hi : P i ∈ cell P j := (cell_mem hp).mpr ne
  rw [← h] at hi
  exact (cell_mem hp).mp hi rfl

theorem Relation.neg (r : Relation P w) : Relation P (-w) := by
  exact ⟨r.full, by simp [Finset.sum_neg_distrib, r.total],
    by simp [neg_smul, Finset.sum_neg_distrib, r.balance]⟩

/-- A nonzero coefficient expresses the deleted point in the affine span
of the rest. Thus each cell used on either side is full-dimensional. -/
theorem Relation.span (r : Relation P w) (hi : w i ≠ 0) :
    affineSpan ℝ (cell P i : Set Space) = ⊤ := by
  let s := (Finset.univ : Finset Site).erase i
  let t := -(w i)⁻¹
  have one : t * (-w i) = 1 := by rw [show t = -(w i)⁻¹ from rfl, neg_mul_neg, inv_mul_cancel₀ hi]
  have total : ∑ j ∈ s, t * w j = 1 := by
    rw [← Finset.mul_sum, show s = Finset.univ.erase i from rfl,
      Finset.sum_erase_eq_sub (Finset.mem_univ i), r.total, zero_sub, one]
  have point : ∑ j ∈ s, (t * w j) • P j = P i := by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [show s = Finset.univ.erase i from rfl, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      r.balance, zero_sub, ← neg_smul, smul_smul, one, one_smul]
  apply eq_top_iff.mpr
  rw [← r.full]
  apply affineSpan_le.mpr
  rintro _ ⟨j, rfl⟩
  by_cases e : j = i
  · subst j
    change P i ∈ affineSpan ℝ (↑(s.image P) : Set Space)
    rw [Finset.coe_image, Set.image_eq_range]
    apply (mem_affineSpan_iff_eq_affineCombination ℝ Space).mpr
    have h : ∑ a : s, t * w a = 1 :=
      (s.sum_attach (fun j => t * w j)).trans total
    refine ⟨Finset.univ, fun a => t * w a, h, ?_⟩
    erw [Finset.affineCombination_eq_linear_combination _ (fun a : s => P a) _ h]
    exact ((s.sum_attach (fun j => (t * w j) • P j)).trans point).symm
  · exact subset_affineSpan ℝ _ (Finset.mem_image_of_mem P
      (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩))

theorem Relation.independent (r : Relation P w) (hi : w i ≠ 0) :
    AffineIndependent ℝ (fun a : (Finset.univ.erase i) => P a) := by
  have h := r.span hi
  rw [cell, Finset.coe_image, Set.image_eq_range] at h
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (n := 3)
    (by simp [Finset.card_erase_of_mem, Site]), ← direction_affineSpan]
  erw [h, AffineSubspace.direction_top, finrank_top]
  simp [Space]

theorem Relation.injective (r : Relation P w)
    (many : ∀ a b : Site, ∃ k, w k ≠ 0 ∧ a ≠ k ∧ b ≠ k) : Function.Injective P := by
  intro a b h
  obtain ⟨k, hk, ha, hb⟩ := many a b
  let A : (Finset.univ.erase k) := ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩
  let B : (Finset.univ.erase k) := ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
  have eq : A = B := (r.independent hk).injective h
  exact congrArg Subtype.val eq

/-- Subtracting a multiple of w that kills one nonzero coordinate
leaves a dependence on just four affinely independent points. -/
theorem Relation.unique (r : Relation P w) (hi : w i ≠ 0)
    (total : ∑ j, v j = 0) (balance : ∑ j, v j • P j = 0) :
    ∃ t : ℝ, ∀ j, v j = t * w j := by
  let t := v i / w i
  let d : Mass := fun j => v j - t * w j
  let s := (Finset.univ : Finset Site).erase i
  have zero : d i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm
  have mass : ∑ j ∈ s, d j = 0 := by
    rw [show s = Finset.univ.erase i from rfl, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      zero, sub_zero]
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, total, r.total, mul_zero, sub_zero]
  have bal : ∑ j ∈ s, d j • P j = 0 := by
    rw [show s = Finset.univ.erase i from rfl, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      zero, zero_smul, sub_zero]
    simp only [d, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      balance, r.balance, smul_zero, sub_zero]
  have h₀ : ∑ a : s, d a = 0 := (s.sum_attach d).trans mass
  have h₁ : ∑ a : s, d a • P a = 0 := (s.sum_attach (fun j => d j • P j)).trans bal
  refine ⟨t, fun j => sub_eq_zero.mp ?_⟩
  change d j = 0
  by_cases e : j = i
  · exact e.symm ▸ zero
  · let a : s := ⟨j, Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩⟩
    exact (r.independent hi).eq_zero_of_sum_eq_zero (w := fun b : s => d b)
      h₀ h₁ a (Finset.mem_univ _)

/-- A convex combination on a subset may be extended by zeros. -/
theorem weights_of_mem {S : Set Space} (sub : S ⊆ range P) (hx : x ∈ convexHull ℝ S) :
    ∃ u, Weights P x u ∧ ∀ i, P i ∉ S → u i = 0 := by
  let T := {y : Space | ∃ u, Weights P y u ∧ ∀ i, P i ∉ S → u i = 0}
  suffices S ⊆ T ∧ Convex ℝ T from convexHull_min this.1 this.2 hx
  constructor
  · intro y hy
    obtain ⟨i, rfl⟩ := sub hy
    refine ⟨fun j => if j = i then 1 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      split <;> norm_num
    · simp
    · simp [ite_smul]
    · intro j hj
      exact if_neg (fun e : j = i => hj (e.symm ▸ hy))
  · rintro y ⟨u, hu, su⟩ z ⟨v, hv, sv⟩ a b ha hb hab
    refine ⟨fun i => a * u i + b * v i, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun i => add_nonneg (mul_nonneg ha (hu.nonneg i)) (mul_nonneg hb (hv.nonneg i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.total, hv.total,
        mul_one, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hu.point, hv.point]
    · intro i hi
      simp only [su i hi, sv i hi, mul_zero, add_zero]

theorem Weights.mem (hu : Weights P x u) {S : Set Space} (support : ∀ i, P i ∉ S → u i = 0) :
    x ∈ convexHull ℝ S := by
  let s := Finset.univ.filter fun i => P i ∈ S
  have zero : ∀ i ∈ Finset.univ, i ∉ s → u i = 0 := by
    intro i hi ni
    exact support i (fun h => ni (Finset.mem_filter.mpr ⟨hi, h⟩))
  have total : ∑ i ∈ s, u i = 1 := (Finset.sum_subset (Finset.subset_univ s) zero).trans hu.total
  have point : ∑ i ∈ s, u i • P i = x := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ s) ?_) hu.point
    intro i hi ni
    rw [zero i hi ni, zero_smul]
  rw [← point]
  exact (convex_convexHull ℝ S).sum_mem (fun i _ => hu.nonneg i) total
    (fun _ hi => subset_convexHull ℝ _ (Finset.mem_filter.mp hi).2)

theorem Weights.shift (hu : Weights P x u) (r : Relation P w) (t : ℝ)
    (bound : ∀ i, t * w i ≤ u i) : Weights P x (fun i => u i - t * w i) := by
  refine ⟨fun i => sub_nonneg.mpr (bound i), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu.total, r.total, mul_zero, sub_zero]
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hu.point, r.balance, smul_zero, sub_zero]

/-- Pivot by the least ratio among positive coefficients. The minimum
is attained even when some of the given convex weights vanish. -/
theorem Relation.cover (r : Relation P w) (pos : ∃ i, 0 < w i)
    (hx : x ∈ convexHull ℝ (range P)) :
    ∃ i, 0 < w i ∧ x ∈ convexHull ℝ (cell P i : Set Space) := by
  obtain ⟨u, hu, _⟩ := weights_of_mem (Set.Subset.refl _) hx
  let s := Finset.univ.filter (fun i => 0 < w i)
  obtain ⟨k, hk⟩ := pos
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun j => u j / w j) hs
  have wi := (Finset.mem_filter.mp hi).2
  let t := u i / w i
  have nt : 0 ≤ t := div_nonneg (hu.nonneg i) wi.le
  have bound : ∀ j, t * w j ≤ u j := by
    intro j
    rcases lt_or_ge 0 (w j) with h | h
    · exact (le_div_iff₀ h).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos nt h).trans (hu.nonneg j)
  refine ⟨i, wi, (hu.shift r t bound).mem ?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ wi.ne').symm
  · exact (hj (Finset.mem_image_of_mem P (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩))).elim

/-- Two representations each missing a positive site coincide, since
the difference has weakly opposite signs at those sites. -/
theorem Relation.rigid (r : Relation P w) (hi : 0 < w i) (hj : 0 < w j)
    (hu : Weights P x u) (hv : Weights P x v) (ui : u i = 0) (vj : v j = 0) : u = v := by
  obtain ⟨t, h⟩ := r.unique (v := fun k => u k - v k) hi.ne'
    (by rw [Finset.sum_sub_distrib, hu.total, hv.total, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, hu.point, hv.point, sub_self])
  have nonpos : t ≤ 0 := by
    apply le_of_mul_le_mul_right _ hi
    rw [zero_mul, ← h i, ui]
    exact sub_nonpos.mpr (hv.nonneg i)
  have nonneg : 0 ≤ t := by
    apply le_of_mul_le_mul_right _ hj
    rw [zero_mul, ← h j, vj, sub_zero]
    exact hu.nonneg j
  have z := le_antisymm nonpos nonneg
  funext k
  exact sub_eq_zero.mp ((h k).trans (by rw [z, zero_mul]))

/-- Face-to-face intersection also holds for arbitrary subfaces of the
cells. This stronger statement will be used for unchanged neighbors. -/
theorem Relation.meet (r : Relation P w) (hi : 0 < w i) (hj : 0 < w j)
    {S T : Set Space} (subS : S ⊆ range P) (subT : T ⊆ range P)
    (mi : P i ∉ S) (mj : P j ∉ T) :
    convexHull ℝ S ∩ convexHull ℝ T = convexHull ℝ (S ∩ T) := by
  refine Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx, hy⟩
  obtain ⟨u, hu, su⟩ := weights_of_mem subS hx
  obtain ⟨v, hv, sv⟩ := weights_of_mem subT hy
  have eq := r.rigid hi hj hu hv (su i mi) (sv j mj)
  subst v
  apply hu.mem
  intro k hk
  by_cases e : P k ∈ S
  · exact sv k (fun ht => hk ⟨e, ht⟩)
  · exact su k e

/-- Any ordering of all positive omissions is a Hamiltonian traversal
of the actual solid. Negating the relation supplies the other traversal. -/
theorem Relation.mesh (r : Relation P w) (hp : Function.Injective P) {n : ℕ}
    (order : Fin n → Site) (pos : 0 < n) (inj : Function.Injective order)
    (sites : ∀ i, 0 < w i ↔ ∃ j, order j = i) :
    HamiltonianMesh (vertices P) (fun j => cell P (order j)) := by
  have positive (j : Fin n) : 0 < w (order j) := (sites _).mpr ⟨j, rfl⟩
  have sub (j : Fin n) : (cell P (order j) : Set Space) ⊆ range P := by
    rw [← coe_vertices]
    exact cell_subset P _
  have miss (j : Fin n) : P (order j) ∉ cell P (order j) := fun h => (cell_mem hp).mp h rfl
  refine ⟨pos, (cell_injective hp).comp inj,
    fun j => ⟨cell_card hp _, cell_subset _ _, r.span (positive j).ne'⟩, ?_, ?_, ?_⟩
  · rw [coe_vertices]
    refine Subset.antisymm (Set.iUnion_subset fun j => convexHull_mono (sub j)) ?_
    intro x hx
    obtain ⟨i, hi, h⟩ := r.cover ⟨_, positive ⟨0, pos⟩⟩ hx
    obtain ⟨j, rfl⟩ := (sites i).mp hi
    exact Set.mem_iUnion.mpr ⟨j, h⟩
  · exact fun i j => r.meet (positive i) (positive j) (sub i) (sub j) (miss i) (miss j)
  · intro i j hij
    rw [Finset.filter_mem_eq_inter]
    exact cell_inter_card hp (fun h => by have := inj h; omega)

end PolytopeGeometry.FiveSite
