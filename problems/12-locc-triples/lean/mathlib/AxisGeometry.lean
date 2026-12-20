import Endpoints
import ProjectionTrace

/-!
Construct the three support vectors from a common axis w and an orthogonal
direction z. The signed inner product test becomes the exact condition
required for the two complementary physical branches.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
open scoped Matrix
noncomputable section

variable {W S : Gate} (G : Chart W) (H : Chart S) (K : Chart (S*Wᴴ))

def finalAxis (S : Gate) (r p : ℝ) (w z : V) := act S (r • z - p • w)

structure AxisData (b : Bool) (r p : ℝ) (w z : V) : Prop where
  norm : dot w w=1
  unit : dot z z=1
  first : (G.signed b).proj w=w
  second : (G.signed b).coord z=0
  circle : r^2+p^2=1
  preimage : act Sᴴ w = r • w + p • z
  leftArea : ∀ c, (H.signed c).area w z=0
  rightArea : ∀ c, (K.signed c).area w (act W z)=0

namespace AxisData
variable {G H K} {b : Bool} {r p : ℝ} {w z : V}

theorem orth (h : AxisData G H K b r p w z) : dot w z = 0 :=
  Plane.orthogonal h.first h.second

theorem fixed (h : AxisData G H K b r p w z) :
    act W w = sign b • w := by
  have e := G.signed_eigen b ((G.signed b).coord w)
  change act W ((G.signed b).proj w) = sign b • (G.signed b).proj w at e
  rwa [h.first] at e

theorem orthogonal_second (h : AxisData G H K b r p w z) :
    dot w (sign b • act W z)=0 := by
  have adj := G.signed_eigen_adj b ((G.signed b).coord w)
  change act Wᴴ ((G.signed b).proj w) = sign b • (G.signed b).proj w at adj
  rw [h.first] at adj
  rw [dot_smul',dot_comm,act_dual G.unit,adj,dot_smul',dot_comm,h.orth]
  ring

theorem unit_second (h : AxisData G H K b r p w z) :
    dot (sign b • act W z) (sign b • act W z)=1 := by
  rw [dot_smul,dot_smul',act_isometry G.unit,h.unit,mul_one,sign_mul]

theorem unit_third (h : AxisData G H K b r p w z) :
    dot (finalAxis S r p w z) (finalAxis S r p w z) = 1 := by
  rw [finalAxis,act_isometry H.unit,dot_sub,dot_sub',dot_sub']
  simp only [dot_smul,dot_smul',h.unit,h.norm,h.orth,dot_comm z w]
  nlinarith only [h.circle]

theorem orthogonal_third (h : AxisData G H K b r p w z) :
    dot w (finalAxis S r p w z) = 0 := by
  rw [dot_comm,finalAxis,act_dual H.unit,h.preimage,dot_sub,dot_add',dot_add']
  simp only [dot_smul,dot_smul',h.unit,h.norm,h.orth,dot_comm z w]
  ring

theorem first_area (h : AxisData G H K b r p w z) (c : Bool) :
    (G.signed c).area w z=0 := by
  by_cases e : c=b
  · subst c
    rw [Plane.area,h.second]
    simp [ip]
  · have diff : c = !b := by cases b <;> cases c <;> simp_all
    rw [diff,Plane.area,← h.first,Plane.proj,G.cross_signed]
    simp [ip]

theorem third_area (h : AxisData G H K b r p w z) (c : Bool) :
    (K.signed c).area (act W w) (act W z)=0 := by
  rw [h.fixed,Plane.area,map_smul,mul_smul_comm,ip_smul]
  exact mul_eq_zero_of_right _ (h.rightArea c)

theorem second_image (h : AxisData G H K b r p w z) :
    W * supportP w z * Wᴴ = supportP w (sign b • act W z) := by
  rw [support_image G.unit,h.fixed,supportP,supportP,gamma_smul_left,gamma_smul]

theorem third_image (h : AxisData G H K b r p w z) :
    S * supportP w z * Sᴴ = supportP w (finalAxis S r p w z) :=
  support_canonical h.norm h.unit h.orth r p h.circle H.unit h.preimage

theorem support_score (h : AxisData G H K b r p w z)
    (score : dot (z + finalAxis S r p w z) (sign b • act W z + finalAxis S r p w z) < 0) :
    Supports w ![z,sign b • act W z,finalAxis S r p w z] := by
  have all : ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨h.norm,?_,?_,?_⟩
  · intro i
    rcases all i with rfl | rfl | rfl
    · exact h.unit
    · exact h.unit_second
    · exact h.unit_third
  · intro i
    rcases all i with rfl | rfl | rfl
    · exact h.orth
    · exact h.orthogonal_second
    · exact h.orthogonal_third
  · let x := sign b • act W z
    let y := finalAxis S r p w z
    change 1 + dot x y + dot y z + dot x z < 0
    change dot (z+y) (x+y) < 0 at score
    rw [dot_add,dot_add',dot_add',dot_comm z x,dot_comm z y,dot_comm y x] at score
    have yy : dot y y = 1 := h.unit_third
    linarith only [score,yy]

end AxisData

theorem signed_protocol {U : Input}
    (normal : normalized U) {G : Chart (U 1)} {H : Chart (U 2)}
    {K : Chart (U 2*(U 1)ᴴ)}
    {b : Bool} {r p : ℝ} {w z : V}
    (axis : AxisData G H K b r p w z)
    (score : dot (z + finalAxis (U 2) r p w z)
      (sign b • act (U 1) z + finalAxis (U 2) r p w z) < 0) : exactTree U := by
  apply physical_split (w := w)
    (n := ![z,sign b • act (U 1) z,finalAxis (U 2) r p w z]) _ normal.1
  refine ⟨axis.support_score score,?_,?_⟩
  · intro i
    have all : ∀ j : Label, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases all i with rfl | rfl | rfl
    · rw [normal.2.1,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    · exact axis.second_image
    · exact axis.third_image
  · have trW : Matrix.trace (U 1) = 0 := by
      have tr := normalized_relative_trace normal (show (0:Label) ≠ 1 by decide)
      rwa [normal.2.1,Matrix.conjTranspose_one,Matrix.mul_one] at tr
    have trS : Matrix.trace (U 2) = 0 := by
      have tr := normalized_relative_trace normal (show (0:Label) ≠ 2 by decide)
      rwa [normal.2.1,Matrix.conjTranspose_one,Matrix.mul_one] at tr
    have trR := normalized_relative_trace normal (show (1:Label) ≠ 2 by decide)
    apply trace_by_pairs normal (support_orthoprojector axis.norm axis.unit axis.orth).1
      (G.compressed_trace trW w z axis.first_area)
      (H.compressed_trace trS w z axis.leftArea)
    rw [support_image G.unit]
    exact K.compressed_trace trR _ _ axis.third_area

/-- Evidence at a real compression eigenvalue.  The first two vectors
    record the signed transfer and the real score before normalization. -/
structure Candidate (b : Bool) (r : ℝ) (x y : ℂ) : Prop where
  shape : ∃ p : ℝ, ∃ w z : V, AxisData G H K b r p w z ∧
    H.moving.lift x = -z-finalAxis S r p w z ∧
    K.moving.lift y = -act W z-sign b • finalAxis S r p w z

theorem Candidate.nonzero {G : Chart W} {H : Chart S} {K : Chart (S*Wᴴ)}
    {b : Bool} {r : ℝ} {x y : ℂ}
    (q : Candidate G H K b r x y) (gs : G.s ≠ 0) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra! zero
  obtain ⟨p,w,z,h,u,v⟩ := q.shape
  rw [zero.1,map_zero] at u
  rw [zero.2,map_zero] at v
  have f := (sub_eq_zero.mp u.symm).symm
  rw [f,smul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg] at v
  have nz := G.D_unique gs b h.second v.symm
  have norm := h.unit
  rw [nz,dot_zero] at norm
  exact zero_ne_one norm

theorem candidate_protocol {U : Input}
    (normal : normalized U) {G : Chart (U 1)} {H : Chart (U 2)}
    {K : Chart (U 2*(U 1)ᴴ)}
    {b : Bool} {r : ℝ} {x y : ℂ} (q : Candidate G H K b r x y)
    (negative : sign b * dot (H.moving.lift x) (K.moving.lift y) < 0) :
    exactTree U := by
  obtain ⟨p,w,z,h,u,v⟩ := q.shape
  apply signed_protocol normal h
  let a := finalAxis (U 2) r p w z
  have e : sign b • K.moving.lift y = -(sign b • act (U 1) z + a) := by
    rw [v,smul_sub,smul_neg,smul_smul,sign_mul,one_smul]
    unfold a
    abel
  have f : H.moving.lift x = -(z+a) := by rw [u]; unfold a; abel
  rw [← dot_smul',e,f,← neg_one_smul ℝ (z+a),
    ← neg_one_smul ℝ (sign b • act (U 1) z + a),dot_smul,dot_smul',
    neg_one_mul,neg_one_mul,neg_neg] at negative
  exact negative

end
#print axioms signed_protocol
end LOCC.Six
