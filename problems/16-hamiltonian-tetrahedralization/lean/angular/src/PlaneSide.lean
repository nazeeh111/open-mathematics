import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Charging a side in a straight drawing

Coordinates are arbitrary real numbers. The old side is xy and the two
tips are a,b, in the order for which xya and xby have positive area.
No angle, convexity, owner or availability is a supplied input.
-/

noncomputable section
open Set
open scoped Classical

namespace PlaneCharge

abbrev Point := ℝ × ℝ

/-- Twice the signed area. -/
def area (x y z : Point) : ℝ :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)

def score (L x : Point) : ℝ := L.1 * x.1 + L.2 * x.2

def Cross (x y a b : Point) : Prop :=
  (openSegment ℝ x y ∩ openSegment ℝ a b).Nonempty

structure Side (x y a b : Point) : Prop where
  left : 0 < area x y a
  right : 0 < area x b y

variable {x y a b z : Point}

theorem cyclic (x y z : Point) : area y z x = area x y z := by
  unfold area
  ring

theorem flip (x y z : Point) : area x z y = -area x y z := by
  unfold area
  ring

@[simp] theorem area_self (x a : Point) : area x a a = 0 := by unfold area; ring
@[simp] theorem area_center (x a : Point) : area x x a = 0 := by simp [area]
@[simp] theorem area_end (x a : Point) : area x a x = 0 := by simp [area]

theorem positive_distinct (h : 0 < area x y z) : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst_vars <;> simp at h

theorem Side.reverse (h : Side x y a b) : Side y x b a := by
  constructor
  · rw [← cyclic y x b]
    exact h.right
  · rw [cyclic x y a]
    exact h.left

theorem Side.different (h : Side x y a b) :
    x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ a ≠ b := by
  obtain ⟨xy,ya,ax⟩ := positive_distinct h.left
  obtain ⟨xb,by',_⟩ := positive_distinct h.right
  refine ⟨xy,ax.symm,xb,ya,by'.symm,?_⟩
  intro e
  subst b
  have v := h.right
  rw [flip x y a] at v
  linarith only [h.left,v]

/-- The sum of the two endpoint tests is strictly negative. -/
theorem Side.sum (h : Side x y a b) : area x a b + area y b a < 0 := by
  have u : area x a b + area y b a = -(area x y a + area x b y) := by
    unfold area
    ring
  rw [u]
  exact neg_neg_of_pos (add_pos h.left h.right)

/-- Determinant relation for four rays from one origin. -/
theorem bracket (x y a b z : Point) :
    area x y a * area x b z =
      area x y b * area x a z - area x y z * area x a b := by
  unfold area
  ring

/-- Equality with nonnegative coefficients tests membership in a closed
triangle by every linear functional. -/
theorem relation (x y z w L : Point) :
    area x y z * (score L w - score L x) +
    area x z w * (score L y - score L x) +
    area x w y * (score L z - score L x) = 0 := by
  unfold area score
  ring

theorem no_peak {w : Point} (L : Point)
    (yz : 0 < area x y z) (zw : 0 ≤ area x z w) (wy : 0 ≤ area x w y)
    (hy : score L y < score L x) (hz : score L z < score L x)
    (hw : score L w < score L x) : False := by
  have c₁ := mul_neg_of_pos_of_neg yz (sub_neg.mpr hw)
  have c₂ := mul_nonpos_of_nonneg_of_nonpos zw (sub_nonpos.mpr hy.le)
  have c₃ := mul_nonpos_of_nonneg_of_nonpos wy (sub_nonpos.mpr hz.le)
  linarith only [c₁,c₂,c₃,relation x y z w L]

theorem Side.no_peak (h : Side x y a b) (bad : 0 ≤ area x a b)
    (L : Point) (hy : score L y < score L x) (ha : score L a < score L x)
    (hb : score L b < score L x) : False :=
  PlaneCharge.no_peak L h.left bad h.right.le hy ha hb

/-- The exact affine relation between the four original points. -/
private theorem coordinates (x y a b : Point) :
    (-area y b a) • x + (-area x a b) • y =
      area x b y • a + area x y a • b := by
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,area] <;> ring

/-- The line through xy meets the open segment ab at the signed
barycentric position used to choose the blocked end. -/
theorem Side.cut (h : Side x y a b) :
    ∃ u v : ℝ, u+v = 1 ∧ (0 < u ↔ area y b a < 0) ∧
      (0 < v ↔ area x a b < 0) ∧ (v = 0 ↔ area x a b = 0) ∧
      u • x + v • y ∈ openSegment ℝ a b := by
  let d := area x y a + area x b y
  have pos : 0 < d := add_pos h.left h.right
  refine ⟨(-area y b a)/d,(-area x a b)/d,?_,?_,?_,?_,
    area x b y/d,area x y a/d,div_pos h.right pos,div_pos h.left pos,?_,?_⟩
  · rw [← add_div, div_eq_iff pos.ne']
    unfold d area
    ring
  · rw [lt_div_iff₀ pos,zero_mul,neg_pos]
  · rw [lt_div_iff₀ pos,zero_mul,neg_pos]
  · rw [div_eq_zero_iff]
    simp [pos.ne']
  · rw [← add_div,add_comm,div_self pos.ne']
  · simp only [div_eq_inv_mul, mul_smul, ← smul_add]
    exact congrArg (fun q : Point => d⁻¹ • q) (coordinates x y a b).symm

theorem Side.aligned (h : Side x y a b) (zero : area x a b = 0) :
    x ∈ openSegment ℝ a b := by
  obtain ⟨u,v,sum,_,_,eq,inside⟩ := h.cut
  have vz := eq.mpr zero
  have uz : u = 1 := by linarith only [sum,vz]
  simpa only [vz,uz,one_smul,zero_smul,add_zero] using inside

theorem area_affine (a b x y : Point) (u v : ℝ) (h : u+v = 1) :
    area a b (u • x + v • y) = u * area a b x + v * area a b y := by
  rw [show v = 1 - u from by linarith only [h]]
  simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Side.cross_iff (h : Side x y a b) :
    Cross x y a b ↔ area x a b < 0 ∧ area y b a < 0 := by
  constructor
  · rintro ⟨_,⟨u,v,hu,hv,sum,rfl⟩,⟨s,t,_,_,st,e⟩⟩
    have q := congrArg (area a b) e
    rw [area_affine _ _ _ _ _ _ st, area_affine _ _ _ _ _ _ sum, area_end,
      area_self,cyclic x a b,cyclic y a b,flip y b a] at q
    constructor
    · by_contra! nonneg
      have neg : area y b a < 0 := by linarith only [h.sum,nonneg]
      linarith only [q,mul_nonneg hu.le nonneg,mul_pos hv (neg_pos.mpr neg)]
    · by_contra! nonneg
      have neg : area x a b < 0 := by linarith only [h.sum,nonneg]
      linarith only [q,mul_neg_of_pos_of_neg hu neg,
        mul_nonpos_of_nonneg_of_nonpos hv.le (neg_nonpos.mpr nonneg)]
  · rintro ⟨sx,sy⟩
    obtain ⟨u,v,sum,f,g,_,inside⟩ := h.cut
    exact ⟨_,⟨u,v,f.mpr sy,g.mpr sx,sum,rfl⟩,inside⟩

theorem Side.blocked (h : Side x y a b) (stop : ¬ Cross x y a b) :
    0 ≤ area x a b ∨ 0 ≤ area y b a := by
  by_cases u : area x a b < 0
  · exact Or.inr (le_of_not_gt (fun v => stop (h.cross_iff.mpr ⟨u,v⟩)))
  exact Or.inl (le_of_not_gt u)

#print axioms Side.cross_iff
#print axioms Side.aligned
#print axioms Side.blocked

end PlaneCharge
