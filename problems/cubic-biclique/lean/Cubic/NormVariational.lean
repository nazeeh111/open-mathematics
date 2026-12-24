import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The variational part of the cubic normalization. Write `x = a²` entrywise and
maximize `xᵀHx` with `a ≥ 0` and `∑ aᵢ³ ≤ 1`. Convex interpolation in `x`
and equality in Young's inequality give the equation even at zero coordinates.
-/

noncomputable section

namespace Cubic.Normalization

open Matrix Finset
open scoped Matrix

variable {S : Type*} [Fintype S]

private def admissible (a : S → ℝ) : Prop :=
  0 ≤ a ∧ ∑ i, a i ^ 3 ≤ 1

private noncomputable def squares (a : S → ℝ) : S → ℝ := fun i => a i ^ 2

private lemma young {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 * (u ^ 2 * v) ≤ 2 * u ^ 3 + v ^ 3 := by
  have h : 0 ≤ (u - v) ^ 2 * (2 * u + v) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith only [h]

private lemma young_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 2 * u ^ 3 + v ^ 3 - 3 * (u ^ 2 * v) = 0) : u = v := by
  have h' : (u - v) ^ 2 * (2 * u + v) = 0 := by linarith only [h]
  rcases mul_eq_zero.mp h' with hz | hz
  · exact sub_eq_zero.mp (pow_eq_zero hz)
  · linarith

private lemma young_tight {a b : S → ℝ} (ha : admissible a) (hb : admissible b)
    (h : 1 ≤ squares a ⬝ᵥ b) : a = b := by
  let d (i : S) := 2 * a i ^ 3 + b i ^ 3 - 3 * (a i ^ 2 * b i)
  have hd (i : S) (_ : i ∈ univ) : 0 ≤ d i :=
    sub_nonneg.mpr (young (ha.1 i) (hb.1 i))
  have hsum : ∑ i, d i = 0 := by
    refine le_antisymm ?_ (sum_nonneg hd)
    simp only [d, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum]
    change 1 ≤ ∑ i, a i ^ 2 * b i at h
    linarith only [ha.2, hb.2, h]
  funext i
  exact young_eq (ha.1 i) (hb.1 i) ((sum_eq_zero_iff_of_nonneg hd).mp hsum i (mem_univ i))

/-- Convexity of the feasible set in the squared variables. -/
private lemma interpolate {a b : S → ℝ} (ha : admissible a) (hb : admissible b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ z, admissible z ∧ squares z = (1 - t) • squares a + t • squares b := by
  let u := (1 - t) • squares a + t • squares b
  have hs := sub_nonneg.mpr ht'
  have hu (i : S) : 0 ≤ u i :=
    add_nonneg (mul_nonneg hs (sq_nonneg _)) (mul_nonneg ht (sq_nonneg _))
  let z := fun i => Real.sqrt (u i)
  have hz (i : S) : 0 ≤ z i := Real.sqrt_nonneg _
  have hz2 (i : S) : z i ^ 2 = (1 - t) * a i ^ 2 + t * b i ^ 2 :=
    Real.sq_sqrt (hu i)
  refine ⟨z, ⟨hz, ?_⟩, funext hz2⟩
  calc
    ∑ i, z i ^ 3 ≤ ∑ i, ((1 - t) * a i ^ 3 + t * b i ^ 3) := by
      refine sum_le_sum fun i _ => ?_
      have h₁ := mul_le_mul_of_nonneg_left (young (ha.1 i) (hz i)) hs
      have h₂ := mul_le_mul_of_nonneg_left (young (hb.1 i) (hz i)) ht
      linarith only [h₁, h₂, congrArg (· * z i) (hz2 i)]
    _ ≤ 1 := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left ha.2 hs, mul_le_mul_of_nonneg_left hb.2 ht]

private lemma compact_admissible :
    IsCompact {a : S → ℝ | admissible a} := by
  have hc : Continuous (fun a : S → ℝ => ∑ i, a i ^ 3) :=
    continuous_finset_sum univ fun i _ => (continuous_apply i).pow 3
  refine (isCompact_Icc (a := (0 : S → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · exact isClosed_Ici.inter (isClosed_le hc continuous_const)
  intro a ha
  refine ⟨ha.1, fun i => ?_⟩
  change a i ≤ 1
  refine le_of_pow_le_pow_left₀ (n := 3) (by decide) zero_le_one ?_
  rw [one_pow]
  exact (single_le_sum (f := fun j => a j ^ 3)
    (fun j _ => pow_nonneg (ha.1 j) _) (mem_univ i)).trans ha.2

/-- Scale a nonzero vector to the positive part of the unit ℓ³ sphere. -/
private lemma scale {g : S → ℝ} (hg : 0 ≤ g) (hpos : ∃ i, 0 < g i) :
    ∃ (b : S → ℝ) (r : ℝ), 0 < r ∧ 0 ≤ b ∧ ∑ i, b i ^ 3 = 1 ∧ g = r • b := by
  let m := ∑ i, g i ^ 3
  obtain ⟨i, hi⟩ := hpos
  have hm : 0 < m :=
    sum_pos' (fun j _ => pow_nonneg (hg j) _) ⟨i, mem_univ _, pow_pos hi _⟩
  have hm' : m ≤ (m + 1) ^ 3 := by
    linarith only [hm, sq_nonneg m, pow_pos hm 3]
  obtain ⟨r, hr, hr3⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := m + 1)
    (by linarith only [hm]) (continuous_id.pow 3).continuousOn
    (show m ∈ Set.Icc ((0 : ℝ) ^ 3) ((m + 1) ^ 3) from ⟨by simpa using hm.le, hm'⟩)
  change r ^ 3 = m at hr3
  have hr' : 0 < r := lt_of_le_of_ne hr.1 (by
    intro he
    rw [← he, zero_pow (by decide : 3 ≠ 0)] at hr3
    exact hm.ne hr3)
  refine ⟨fun j => g j / r, r, hr', fun j => div_nonneg (hg j) hr'.le, ?_, ?_⟩
  · simp only [div_pow]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hr3]
    exact mul_inv_cancel₀ hm.ne'
  · funext j
    exact (mul_div_cancel₀ _ hr'.ne').symm

variable {H : Matrix S S ℝ}

private lemma continuous_objective (H : Matrix S S ℝ) :
    Continuous fun a => squares a ⬝ᵥ H *ᵥ squares a := by
  unfold squares Matrix.mulVec dotProduct
  exact continuous_finset_sum univ fun i _ =>
    ((continuous_apply i).pow 2).mul (continuous_finset_sum univ fun j _ =>
      continuous_const.mul ((continuous_apply j).pow 2))

private lemma objective_pos (hn : ∀ i j, 0 ≤ H i j) (h : ∃ i j, 0 < H i j) :
    ∃ a, admissible a ∧ 0 < squares a ⬝ᵥ H *ᵥ squares a := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨a, r, hr, ha, ha3, he⟩ :=
    scale (g := (1 : S → ℝ)) (fun _ => zero_le_one) ⟨i, zero_lt_one⟩
  have hpos (k : S) : 0 < squares a k := by
    have he' : (1 : ℝ) = r * a k := congrFun he k
    exact sq_pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at he'; exact one_ne_zero he')
  have hg (k l : S) : 0 ≤ H k l * squares a l := mul_nonneg (hn k l) (hpos l).le
  refine ⟨a, ⟨ha, ha3.le⟩, sum_pos' (fun k _ =>
    mul_nonneg (hpos k).le (sum_nonneg (fun l _ => hg k l))) ?_⟩
  exact ⟨i, mem_univ _, mul_pos (hpos i) (sum_pos' (fun l _ => hg i l)
    ⟨j, mem_univ _, mul_pos hij (hpos j)⟩)⟩

/-- A positive quadratic maximum also maximizes the supporting linear functional.
If the latter increased from x to y, taking t = 1 - q(x)/(yᵀHx) would improve q.
-/
private lemma linear_maximum (hs : Hᵀ = H) (hn : ∀ i j, 0 ≤ H i j)
    {a : S → ℝ} (ha : admissible a) (hpos : 0 < squares a ⬝ᵥ H *ᵥ squares a)
    (hmax : ∀ z, admissible z → squares z ⬝ᵥ H *ᵥ squares z ≤ squares a ⬝ᵥ H *ᵥ squares a)
    {b : S → ℝ} (hb : admissible b) :
    squares b ⬝ᵥ H *ᵥ squares a ≤ squares a ⬝ᵥ H *ᵥ squares a := by
  let x := squares a
  let y := squares b
  let c := x ⬝ᵥ H *ᵥ x
  let d := y ⬝ᵥ H *ᵥ x
  let e := y ⬝ᵥ H *ᵥ y
  have hxy : x ⬝ᵥ H *ᵥ y = d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have he : 0 ≤ e :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      (sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg _))
  change 0 < c at hpos
  change d ≤ c
  by_contra! h
  have hd := hpos.trans h
  let t := (d - c) / d
  have ht : 0 < t := div_pos (sub_pos.mpr h) hd
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hpos])
  have htd : t * d = d - c := div_mul_cancel₀ _ hd.ne'
  obtain ⟨z, hz, hz2⟩ := interpolate ha hb ht.le ht'
  have hbound := hmax z hz
  rw [hz2] at hbound
  change ((1 - t) • x + t • y) ⬝ᵥ H *ᵥ ((1 - t) • x + t • y) ≤ c at hbound
  have hstrict : c < ((1 - t) • x + t • y) ⬝ᵥ H *ᵥ ((1 - t) • x + t • y) := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hxy]
    change c < (1 - t) * ((1 - t) * c + t * d) + t * ((1 - t) * d + t * e)
    linarith only [congrArg (· * t) htd, mul_pos (sq_pos_of_pos ht) (add_pos_of_pos_of_nonneg hpos he)]
  exact (not_lt.mpr hbound) hstrict

/-- Existence of a nonnegative cubic normalization vector for a nonzero,
entrywise nonnegative symmetric matrix. This part needs no inertia assumption. -/
theorem exists_vector (hs : Hᵀ = H) (hn : ∀ i j, 0 ≤ H i j) (h : ∃ i j, 0 < H i j) :
    ∃ (a : S → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 ≤ a i) ∧ ∑ i, a i ^ 3 = 1 ∧
      H *ᵥ (fun i => a i ^ 2) = c • a := by
  obtain ⟨w, hw, hpos⟩ := objective_pos hn h
  obtain ⟨a, ha, hmax⟩ := compact_admissible.exists_isMaxOn ⟨w, hw⟩
    (continuous_objective H).continuousOn
  have hc : 0 < squares a ⬝ᵥ H *ᵥ squares a := hpos.trans_le (hmax hw)
  let g := H *ᵥ squares a
  have hg : 0 ≤ g := fun i => sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg _)
  have hgpos : ∃ i, 0 < g i := by
    by_contra! hz
    exact (not_le.mpr hc) (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hz i))
  obtain ⟨b, r, hr, hb, hb3, he⟩ := scale hg hgpos
  have hb' : admissible b := ⟨hb, hb3.le⟩
  have hlin := linear_maximum hs hn ha hc (fun _ hz => hmax hz) hb'
  change squares b ⬝ᵥ g ≤ squares a ⬝ᵥ g at hlin
  rw [he, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hlin
  have hbb : squares b ⬝ᵥ b = 1 := by
    change ∑ i, b i ^ 2 * b i = 1
    simpa only [← pow_succ] using hb3
  rw [hbb] at hlin
  have heq := young_tight ha hb' (le_of_mul_le_mul_left hlin hr)
  subst b
  exact ⟨a, r, hr, hb, hb3, he⟩

end Cubic.Normalization
