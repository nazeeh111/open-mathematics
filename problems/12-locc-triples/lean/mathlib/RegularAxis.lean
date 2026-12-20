import AxisGeometry

/-!
For an interior eigenvalue r, the component of R_Sᵀ w orthogonal to w
is nonzero. Normalizing it supplies a plane and the transfer identities.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
open scoped Matrix
noncomputable section

theorem Chart.preimage_area {S : Gate} (H : Chart S) {w z : V} {r p : ℝ}
    (hp : p ≠ 0) (y : act Sᴴ w = r • w + p • z) (c : Bool) :
    (H.signed c).area w z = 0 := by
  have proj := H.coord_signed_adj c w
  rw [y,map_add,map_smul,map_smul] at proj
  apply area_scale_right _ _ _ ((sign c-r)/p)
  apply smul_right_injective _ hp
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ hp,sub_smul,← proj]
  abel

theorem cubic_turn {S : Gate} (H : Chart S) {r p : ℝ} {w z : V}
    (circle : r^2+p^2=1) (y : act Sᴴ w = r • w + p • z) :
    p • finalAxis S r p w z = r • w - act S w := by
  have h : p • (r • z-p • w) = r • act Sᴴ w - w := by
    rw [y,smul_sub,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      show p*p = 1-r*r by nlinarith only [circle],sub_smul,one_smul,mul_comm p r]
    abel
  rw [finalAxis,← map_smul,h,map_sub,map_smul,act_adjoint' H.unit]

variable {W S : Gate} (G : Chart W) (H : Chart S) (K : Chart (S*Wᴴ)) (b : Bool)

theorem regular_shape {r p : ℝ} {u : ℂ}
    (norm : dot ((G.signed b).lift u) ((G.signed b).lift u) = 1)
    (ev : G.A (S := S) b u = r • u)
    (hp : p ≠ 0) (circle : r^2+p^2=1) :
    let w := (G.signed b).lift u
    let z := p⁻¹ • (act Sᴴ w - r • w)
    AxisData G H K b r p w z := by
  let w := (G.signed b).lift u
  let z := p⁻¹ • (act Sᴴ w - r • w)
  have unit : dot z z = 1 := by
    unfold z
    rw [dot_smul,dot_smul',eigen_distance G H b ev,norm,mul_one,
      show 1-r^2 = p^2 by linarith only [circle],← mul_assoc,← pow_two,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hp)]
  have zero : (G.signed b).coord z = 0 := by
    unfold z
    rw [map_smul,map_sub,map_smul]
    change p⁻¹ • (G.A (S := S) b u - r • (G.signed b).coord ((G.signed b).lift u)) = 0
    rw [ev,Plane.project,sub_self,smul_zero]
  have y : act Sᴴ w = r • w + p • z := by
    unfold z
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
    abel
  change AxisData G H K b r p w z
  refine ⟨norm,unit,Plane.proj_equal,zero,circle,y,H.preimage_area hp y,?_⟩
  apply K.preimage_area (r := r * sign b) hp
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    act_mul G.unit H.unit.adjoint,y,map_add,map_smul,map_smul,
    show act W w = sign b • w from G.signed_eigen b u,smul_smul]

theorem regular_candidate {r p : ℝ} {u : ℂ}
    (norm : dot ((G.signed b).lift u) ((G.signed b).lift u) = 1)
    (ev : G.A (S := S) b u = r • u)
    (hp : p ≠ 0) (circle : r^2+p^2=1) :
    Candidate G H K b r (p⁻¹ • G.B H b u) (p⁻¹ • G.B K b u) := by
  let w := (G.signed b).lift u
  let z := p⁻¹ • (act Sᴴ w - r • w)
  have data : AxisData G H K b r p w z := regular_shape G H K b norm ev hp circle
  have v := cubic_turn H circle data.preimage
  refine ⟨p,w,z,data,?_,?_⟩
  · rw [map_smul,G.B_lift]
    apply smul_right_injective _ hp
    dsimp only
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul,smul_sub,smul_neg,v]
    change act S w - act Sᴴ w = _
    rw [data.preimage]
    abel
  · rw [map_smul,G.B_lift]
    apply smul_right_injective _ hp
    dsimp only
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul,smul_sub,smul_neg,
      smul_comm p (sign b),v]
    change act (S*Wᴴ) w - act (S*Wᴴ)ᴴ w = _
    rw [act_mul H.unit G.unit.adjoint,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      act_mul G.unit H.unit.adjoint,show act Wᴴ w = sign b • w from G.signed_eigen_adj b u,
      data.preimage,map_smul,map_add,map_smul,map_smul,data.fixed,smul_sub,
      smul_comm r (sign b)]
    abel

def delivered (r : ℝ) (x y : ℂ) : Prop :=
  Candidate G H K b r x y ∧
  TransferLine (coordMatrix (transfer G H.moving K.moving b))
    (leftSlope H) (leftBase G H b) (rightSlope K b) (rightBase G K b) r (point x) (point y)

theorem certificate (gs : G.s ≠ 0)
    (orientation : sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0)
    {r : ℝ} {x y : ℂ} (q : Candidate G H K b r x y)
    (first : transfer G H.moving K.moving b y =
      (leftSlope H*r+leftBase G H b) • (I*x))
    (second : reverseTransfer G H.moving K.moving b x =
      (rightSlope K b*r+rightBase G K b) • (I*y)) :
    delivered G H K b r x y := by
  have forward := congrArg point first
  have backward := congrArg point second
  rw [← coord_mv,point_scale,point_turn] at forward backward
  rw [← transfer_dual] at backward
  refine ⟨q,?_,forward,backward⟩
  apply point_nz.mpr
  intro zero
  have xn := (q.nonzero gs).resolve_right (not_ne_iff.mpr zero)
  have dt : det (tr (coordMatrix (transfer G H.moving K.moving b))) ≠ 0 := by
    intro eq
    have bad : det (coordMatrix (transfer G H.moving K.moving b)) = 0 := by
      simpa [tr,det,mul_comm] using eq
    rw [bad,mul_zero] at orientation
    exact lt_irrefl _ orientation
  have nz := mv_nonzero dt (point_nz.mpr xn)
  rw [backward,zero] at nz
  simp [NonzeroPoint,scale,turn] at nz

theorem regular_delivery (gs : G.s ≠ 0) (hs : H.s ≠ 0) (ks : K.s ≠ 0)
    (orientation : sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0)
    {r p : ℝ} {u : ℂ}
    (norm : dot ((G.signed b).lift u) ((G.signed b).lift u) = 1)
    (ev : G.A (S := S) b u = r • u) (hp : p ≠ 0) (circle : r^2+p^2=1) :
    ∃ x y, delivered G H K b r x y := by
  refine ⟨_,_,certificate G H K b gs orientation
    (regular_candidate G H K b norm ev hp circle) ?_ ?_⟩
  · rw [map_smul,first_transfer G H K b gs hs,ev,smul_smul,← add_smul,map_smul,
      mul_smul_comm,mul_smul_comm,smul_comm]
  · rw [map_smul,second_transfer G H K b gs ks,ev,smul_smul,← add_smul,map_smul,
      mul_smul_comm,mul_smul_comm,smul_comm]

end
#print axioms regular_delivery
end LOCC.Six
