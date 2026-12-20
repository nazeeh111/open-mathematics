import EndpointTransfer

/-!
Both alternatives construct a physical protocol for every normalized
triple. The selected signed plane can have zero, one or two endpoint
eigenvalues. No passage to the closure of a family of inputs is required.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
open scoped Matrix
noncomputable section

variable {W S : Gate} (G : Chart W) (H : Chart S) (K : Chart (S*Wᴴ)) (b : Bool)

theorem all_eigenvalues (gs : G.s ≠ 0) (hs : H.s ≠ 0) (ks : K.s ≠ 0)
    (orientation : sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0)
    {r : ℝ} {v : Point} (ev : eigen (coordMatrix (G.A (S := S) b)) r v) :
    ∃ x y, delivered G H K b r x y := by
  obtain ⟨nz,eq⟩ := coord_eigen ev
  have ne : (G.signed b).lift (number v) ≠ 0 := by
    intro z
    have e := (G.signed b).project (number v)
    rw [z,map_zero] at e
    exact nz e.symm
  obtain ⟨a,_,norm⟩ := dot_normalize ne
  let u := a • number v
  have unit : dot ((G.signed b).lift u) ((G.signed b).lift u) = 1 := by
    unfold u
    rw [map_smul]
    exact norm
  have e : G.A (S := S) b u = r • u := by
    unfold u
    rw [map_smul,eq,smul_comm]
  have distance := eigen_distance G H b e
  dsimp only at distance
  rw [unit,mul_one] at distance
  have nonnegative : 0 ≤ 1-r^2 := by rw [← distance]; exact dot_nonneg _
  rcases nonnegative.eq_or_lt with endpoint | interior
  · exact endpoint_delivery G H K b gs hs ks orientation unit e
      (by linarith only [endpoint])
  · have pos := Real.sqrt_pos.mpr interior
    exact regular_delivery G H K b gs hs ks orientation unit e pos.ne'
      (by rw [Real.sq_sqrt interior.le]; ring)

theorem absent_protocol {U : Input} (normal : normalized U)
    (G : Chart (U 1)) (H : Chart (U 2)) (K : Chart (U 2*(U 1)ᴴ))
    (no : ¬ representatives (U 1) (U 2) (U 2*(U 1)ᴴ)) : exactTree U := by
  obtain ⟨gs,hs,ks⟩ := absent_simple G H K no
  obtain ⟨b,orient⟩ := choose_sign G H K no
  have ha : 0 < leftSlope H := div_pos zero_lt_one (mul_pos zero_lt_two (H.simple hs))
  have hc : 0 < sign b * rightSlope K b := by
    rw [rightSlope,← mul_div_assoc,sign_mul]
    exact div_pos zero_lt_one (mul_pos zero_lt_two (K.simple ks))
  let R := fun (r : ℝ) (_ x y : Point) => Candidate G H K b r (number x) (number y)
  have line : ∀ r v, eigen (coordMatrix (G.A (S := U 2) b)) r v →
      ∃ x y, R r v x y ∧ TransferLine
        (coordMatrix (transfer G H.moving K.moving b))
        (leftSlope H) (leftBase G H b) (rightSlope K b) (rightBase G K b) r x y := by
    intro r v ev
    obtain ⟨x,y,cand,data⟩ := all_eigenvalues G H K b gs hs ks orient ev
    exact ⟨point x,point y,cand,data⟩
  obtain ⟨r,v,x,y,_,proof,negative⟩ := select_line _ _ _ _ _ _ _ _ _ _
    (no_scalar G H K b gs hs ks orient) ha hc (sign_sq b) orient
    (compression_option G H b) (first_coordinates G H K b gs hs)
    (second_coordinates G H K b gs ks) (pencil_division G H K no b) R line
  rw [eval_pair] at negative
  exact candidate_protocol normal proof negative

theorem normalized_ququart (U : Input) (normal : normalized U) : exactTree U := by
  by_cases rep : representatives (U 1) (U 2) (U 2*(U 1)ᴴ)
  · exact rep.protocol normal
  have chart (i : Label) (ne : (0:Label) ≠ i) : Nonempty (Chart (U i)) := by
    apply chart_exists ⟨normal.1.1 _,normal.2.2 _⟩
    have h := normalized_relative_trace normal ne
    rwa [normal.2.1,Matrix.conjTranspose_one,Matrix.mul_one] at h
  obtain ⟨G⟩ := chart 1 (by decide)
  obtain ⟨H⟩ := chart 2 (by decide)
  obtain ⟨K⟩ := chart_exists (normalized_relative normal 1 2)
    (normalized_relative_trace normal (by decide))
  exact absent_protocol normal G H K rep

/-- Either party can be prescribed as the initial sender. -/
theorem both_initiators (U : Input) (h : orthogonalUnitaries U) :
    exactTree U ∧ exactTree (swapInput U) :=
  both_of_normalized normalized_ququart U h

theorem ququart_LOCC : UniversalExactTree :=
  fun U h => Or.inl (both_initiators U h).1

end
#print axioms both_initiators
#print axioms ququart_LOCC
end LOCC.Six
