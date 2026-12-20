import RegularAxis

/-!
At an endpoint the ordinary normalization would divide by zero. Choose
the extra direction from the kernel in Endpoints, then invert the two
moving-plane restrictions directly to recover the same transfer identities.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
open scoped Matrix
noncomputable section

private theorem inverse_angle {s u r : ℝ} (hs : s ≠ 0)
    (circle : u^2+s^2=1) (signed : r^2=1) :
    (((-1/2:ℝ):ℂ) + (((r-u)/(2*s):ℝ):ℂ)*I) *
      (-(1+(r:ℂ)*((u:ℂ)+s*I))) = 1 := by
  apply Complex.ext <;>
    simp only [mul_re,mul_im,neg_re,neg_im,add_re,add_im,ofReal_re,ofReal_im,
      one_re,one_im,I_re,I_im,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,
      sub_zero,zero_sub,neg_zero]
  · field_simp
    nlinarith only [signed,congrArg (fun t : ℝ => s*t) signed]
  · field_simp
    nlinarith only [congrArg (fun t : ℝ => r*t) circle,
      congrArg (fun t : ℝ => u*t) signed]

theorem Chart.endpoint_inverse {S : Gate} (H : Chart S) (hs : H.s ≠ 0)
    (c : Bool) (z : V) :
    let h := H.moving.coord (-z-sign c • act S z)
    H.moving.coord z = (-1/2:ℝ) • h +
      ((sign c-H.u)/(2*H.s)) • (I*h) := by
  let v := H.moving.coord z
  have theta : H.θ = (H.u:ℂ)+(H.s:ℂ)*I := by
    apply Complex.ext <;> simp [Chart.u,Chart.s]
  have h : H.moving.coord (-z-sign c • act S z) =
      (-(1+(sign c:ℂ)*((H.u:ℂ)+H.s*I)))*v := by
    rw [map_sub,map_neg,map_smul,H.coord_moving,theta,Complex.real_smul]
    unfold v
    ring
  dsimp only
  rw [h,Complex.real_smul,Complex.real_smul,← mul_assoc _ I,← add_mul,
    ← mul_assoc,inverse_angle hs H.circle (sign_sq c),one_mul]

private theorem collect_endpoint (x : ℂ) (t d r u s ω : ℝ)
    (signed : t^2=1) (hs : s ≠ 0) :
    t • ((t/2) • x + ω • (I*x)) +
      ((-1/2:ℝ) • x + ((d*r-u)/(2*s)) • (I*x)) =
      (d/(2*s)*r + (t*ω-u/(2*s))) • (I*x) := by
  rw [smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul]
  rw [show t*(t/2)+ -1/2=0 by nlinarith only [signed],zero_smul,zero_add]
  have eq : t*ω + (d*r-u)/(2*s) = d/(2*s)*r + (t*ω-u/(2*s)) := by
    field_simp
    ring
  rw [eq]

theorem endpoint_area {S : Gate} (H : Chart S) (c : Bool) {w z : V}
    (e : (H.signed c).proj w=w) (hz : (H.signed c).coord z = 0) :
    ∀ d, (H.signed d).area w z = 0 := by
  intro d
  by_cases same : d=c
  · rw [same,Plane.area,hz]
    simp [ip]
  · have alt : d= !c := by cases c <;> cases d <;> simp_all
    rw [alt,Plane.area,← e,Plane.proj,H.cross_signed]
    simp [ip]

variable {W S : Gate} (G : Chart W) (H : Chart S) (K : Chart (S*Wᴴ)) (b : Bool)

theorem endpoint_delivery (gs : G.s ≠ 0) (hs : H.s ≠ 0) (ks : K.s ≠ 0)
    (orientation : sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0)
    {r : ℝ} {u : ℂ}
    (norm : dot ((G.signed b).lift u) ((G.signed b).lift u) = 1)
    (ev : G.A (S := S) b u = r • u) (signed : r^2=1) :
    ∃ x y, delivered G H K b r x y := by
  let w := (G.signed b).lift u
  obtain ⟨c,rfl⟩ := sign_all signed
  obtain ⟨d,rd⟩ := endpoint_sign b c
  have sw : act Sᴴ w = sign c • w := eigen_at_endpoint G H b ev signed
  have hw : (H.signed c).proj w=w := H.eigen_proj hs c sw
  have kw : (K.signed d).proj w=w := by
    apply K.eigen_proj ks d
    rw [rd]
    exact endpoint_third G H b (G.signed_eigen b u) sw
  obtain ⟨z,hz,ez,hz₀,kz₀⟩ := endpoint_free G H K b c d norm Plane.proj_equal hw kw
  have shape : AxisData G H K b (sign c) 0 w z := by
    refine ⟨norm,hz,Plane.proj_equal,ez,?_,?_,endpoint_area H c hw hz₀,
      endpoint_area K d kw kz₀⟩
    · simp [signed]
    · rw [sw,zero_smul,add_zero]
  let h := -z-sign c • act S z
  let k := -act W z-sign d • act (S*Wᴴ) (act W z)
  let x := H.moving.coord h
  let y := K.moving.coord k
  have liftH : H.moving.lift x = h := H.endpoint_moving c hz₀
  have liftK : K.moving.lift y = k := K.endpoint_moving d kz₀
  have out : finalAxis S (sign c) 0 w z = sign c • act S z := by
    rw [finalAxis,zero_smul,sub_zero,map_smul]
  have rewr : k = -act W z-sign b • (sign c • act S z) := by
    unfold k
    rw [act_mul H.unit G.unit.adjoint,act_adjoint G.unit,rd,mul_smul]
  have candidate : Candidate G H K b (sign c) x y := by
    refine ⟨0,w,z,shape,?_,?_⟩
    · rw [out,liftH]
    · rw [out,liftK,rewr]
  have diff : k - sign b • h = sign b • z - act W z := by
    rw [rewr]
    unfold h
    rw [smul_sub,smul_neg]
    abel
  obtain ⟨forward,backward⟩ := G.D_pair gs b diff
  rw [Plane.proj_coord_zero _ _ ez,sub_zero,← liftH] at forward
  rw [Plane.proj_coord_zero _ _ ez,smul_zero,sub_zero,← liftK] at backward
  refine ⟨x,y,certificate G H K b gs orientation candidate ?_ ?_⟩
  · change H.moving.coord (G.D b (K.moving.lift y)) = _
    rw [liftK,forward,map_add,map_smul,G.D_restrict,H.endpoint_inverse hs c z]
    simpa only [leftSlope,leftBase,one_mul] using
      collect_endpoint x (sign b) 1 (sign c) H.u H.s (G.omega b H.moving) (sign_sq b) hs
  · change K.moving.coord (G.Dt b (H.moving.lift x)) = _
    rw [liftH,backward,map_add,map_smul,G.Dt_restrict,K.endpoint_inverse ks d (act W z)]
    have value : K.moving.coord (-act W z-sign d • act (S*Wᴴ) (act W z)) = y := rfl
    rw [value,rd]
    simpa only [rightSlope,rightBase,sub_eq_add_neg,neg_smul] using
      collect_endpoint y (sign b) (sign b) (sign c) K.u K.s (-G.omega b K.moving)
        (sign_sq b) ks

end
#print axioms endpoint_delivery
end LOCC.Six
