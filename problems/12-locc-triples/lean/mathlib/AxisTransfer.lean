import SignedPencil

/-!
The transfer equations are identities between maps on a real plane.
A compresses R_Sᵀ to the selected signed plane. B takes coordinates of
the skew part R_S − R_Sᵀ there. The same construction for S Wᴴ supplies
the second skew map. Multiplication by the complex unit I is the quarter turn.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
open scoped Matrix
noncomputable section

namespace Chart
variable {W S : Gate} (G : Chart W) (H : Chart S)

def A (b : Bool) : PairMap :=
  (G.signed b).coord.comp ((act Sᴴ).comp (G.signed b).lift)

def skewMap : End := act S - act Sᴴ

def B (b : Bool) : PairMap :=
  H.moving.coord.comp ((skewMap (S := S)).comp (G.signed b).lift)

theorem skew_value (x : V) :
    skewMap (S := S) x = (2*H.s) • H.moving.rot x := H.skew_action x

theorem B_value (b : Bool) (x : ℂ) :
    G.B H b x = (2*H.s) • (I * H.moving.coord ((G.signed b).lift x)) := by
  change H.moving.coord (skewMap (S := S) _) = _
  rw [H.skew_value,map_smul,Plane.rot,H.moving.project]

theorem B_lift (b : Bool) (x : ℂ) :
    H.moving.lift (G.B H b x) = skewMap (S := S) ((G.signed b).lift x) := by
  rw [G.B_value,H.skew_value,map_smul,Plane.rot]

theorem A_lift (b : Bool) (x : ℂ) :
    (G.signed b).lift (G.A (S := S) b x) =
      (G.signed b).proj (act Sᴴ ((G.signed b).lift x)) := rfl

theorem moving_inverse (x : V) :
    H.moving.coord (act Sᴴ x) = ((H.u:ℂ)-H.s*I)*H.moving.coord x := by
  rw [H.coord_moving_adj]
  have eq : star H.θ = (H.u:ℂ)-H.s*I := by
    apply Complex.ext <;> simp [u,s]
  rw [eq]

include H in
theorem compression_skew (b : Bool) (x y : ℂ) :
    dot (skewMap (S := S) ((G.signed b).lift x)) ((G.signed b).lift y) =
      ip x (G.A (S := S) b y) - ip y (G.A (S := S) b x) := by
  change dot (act S _ - act Sᴴ _) _ = _
  rw [dot_sub,act_dual H.unit,dot_comm (act Sᴴ _),Plane.dual,Plane.dual]
  rfl

variable (K : Chart (S * Wᴴ))

theorem difference (b : Bool) (x : ℂ) :
    let w := (G.signed b).lift x
    K.moving.lift (G.B K b x) - sign b • H.moving.lift (G.B H b x) =
      sign b • act Sᴴ w - act W (act Sᴴ w) := by
  dsimp only
  rw [G.B_lift,G.B_lift]
  simp only [skewMap,LinearMap.sub_apply,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,act_mul H.unit G.unit.adjoint,
    act_mul G.unit H.unit.adjoint,G.signed_eigen_adj,map_smul,smul_sub]
  abel

end Chart

private theorem pull_formula (t u s d ω : ℝ) (z r : ℂ) (ht : t^2=1) (hs : s ≠ 0) :
    let h := (2*s) • (I*z)
    let m := (2*s) • (I*r)
    t • ((t/2) • h + ω • (I*h)) + ((u:ℂ)-s*I)*z - d • r =
      I * ((d/(2*s)) • m + (t*ω-u/(2*s)) • h) := by
  dsimp only
  apply Complex.ext <;>
    simp only [smul_re,smul_im,smul_eq_mul,add_re,add_im,sub_re,sub_im,
      mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,
      zero_sub,add_zero,sub_zero,zero_add]
  · field_simp
    nlinarith only [congrArg (fun v : ℝ => v*s^2*z.im) ht,
      congrArg (fun v : ℝ => v*s*z.im) ht,congrArg (fun v : ℝ => v*z.im) ht]
  · field_simp
    nlinarith only [congrArg (fun v : ℝ => v*s^2*z.re) ht,
      congrArg (fun v : ℝ => v*s*z.re) ht,congrArg (fun v : ℝ => v*z.re) ht]

variable {W S : Gate} (G : Chart W) (H : Chart S) (K : Chart (S * Wᴴ)) (b : Bool)

def leftSlope {S : Gate} (H : Chart S) : ℝ := 1/(2*H.s)
def rightSlope {R : Gate} (K : Chart R) (b : Bool) : ℝ := sign b/(2*K.s)
def leftBase : ℝ := sign b * G.omega b H.moving - H.u/(2*H.s)
def rightBase : ℝ := sign b * (-G.omega b K.moving) - K.u/(2*K.s)

theorem first_transfer (hg : G.s ≠ 0) (hh : H.s ≠ 0) (x : ℂ) :
    transfer G H.moving K.moving b (G.B K b x) =
      I * (G.B H b (leftSlope H • G.A (S := S) b x + leftBase G H b • x)) := by
  have eq := (G.D_pair hg b (G.difference H K b x)).1
  change H.moving.coord (G.D b (K.moving.lift _)) = _
  rw [eq,map_sub,map_add,map_smul,G.D_restrict,H.moving_inverse,← G.A_lift,
    map_add,map_smul,map_smul,G.B_value,G.B_value]
  have rel := pull_formula (sign b) H.u H.s 1 (G.omega b H.moving)
    (H.moving.coord ((G.signed b).lift x))
    (H.moving.coord ((G.signed b).lift (G.A (S := S) b x))) (sign_sq b) hh
  simpa only [one_smul,leftSlope,leftBase] using rel

theorem second_transfer (hg : G.s ≠ 0) (hk : K.s ≠ 0) (x : ℂ) :
    reverseTransfer G H.moving K.moving b (G.B H b x) =
      I * (G.B K b (rightSlope K b • G.A (S := S) b x + rightBase G K b • x)) := by
  have eq := (G.D_pair hg b (G.difference H K b x)).2
  have adj : act W (act Sᴴ ((G.signed b).lift x)) = act (S*Wᴴ)ᴴ ((G.signed b).lift x) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      act_mul G.unit H.unit.adjoint]
  change K.moving.coord (G.Dt b (H.moving.lift _)) = _
  rw [eq,adj,map_sub,map_add,map_smul,G.Dt_restrict,K.moving_inverse,← G.A_lift,
    map_smul,map_add,map_smul,map_smul,G.B_value,G.B_value]
  have rel := pull_formula (sign b) K.u K.s (sign b) (-G.omega b K.moving)
    (K.moving.coord ((G.signed b).lift x))
    (K.moving.coord ((G.signed b).lift (G.A (S := S) b x))) (sign_sq b) hk
  simpa only [neg_smul,sub_eq_add_neg,rightSlope,rightBase] using rel

theorem first_coordinates (hg : G.s ≠ 0) (hh : H.s ≠ 0) (p : Point) :
    mv (coordMatrix (transfer G H.moving K.moving b)) (mv (coordMatrix (G.B K b)) p) =
      turn (mv (coordMatrix (G.B H b))
        (mv (affine (coordMatrix (G.A (S := S) b)) (leftSlope H) (leftBase G H b)) p)) := by
  obtain ⟨x,rfl⟩ : ∃ x, p = point x := ⟨number p,rfl⟩
  rw [coord_mv,coord_mv,coord_affine,coord_mv,first_transfer G H K b hg hh,point_turn]

theorem second_coordinates (hg : G.s ≠ 0) (hk : K.s ≠ 0) (p : Point) :
    mv (tr (coordMatrix (transfer G H.moving K.moving b))) (mv (coordMatrix (G.B H b)) p) =
      turn (mv (coordMatrix (G.B K b))
        (mv (affine (coordMatrix (G.A (S := S) b)) (rightSlope K b) (rightBase G K b)) p)) := by
  obtain ⟨x,rfl⟩ : ∃ x, p = point x := ⟨number p,rfl⟩
  rw [transfer_dual G H.moving K.moving b] -- transfer transpose in coordinates
  rw [coord_mv,coord_mv,coord_affine,coord_mv,second_transfer G H K b hg hk,point_turn]

end
#print axioms first_coordinates
#print axioms second_coordinates
end LOCC.Six
