import SignedTransport
import OneWayGeometry

/-!
The absence of perpendicular representatives prevents a common zero
of the two bilinear forms on nonzero arguments. A fixed sign for the
determinant pencil then selects one of the two signed planes.
-/

namespace LOCC.Six
open Complex LOCC.QuquartTree LOCC.NodeWinding LOCC.Transfer
noncomputable section

def pair (P Q : Plane) : PairMap := P.coord.comp Q.lift

def transfer {U : Gate} (G : Chart U) (P Q : Plane) (b : Bool) : PairMap :=
  P.coord.comp ((G.D b).comp Q.lift)

def reverseTransfer {U : Gate} (G : Chart U) (P Q : Plane) (b : Bool) : PairMap :=
  Q.coord.comp ((G.Dt b).comp P.lift)

theorem transfer_dual {U : Gate} (G : Chart U) (P Q : Plane) (b : Bool) :
    tr (coordMatrix (transfer G P Q b)) = coordMatrix (reverseTransfer G P Q b) := by
  apply coord_dual
  intro x y
  change ip (P.coord (G.D b (Q.lift x))) y = ip x (Q.coord (G.Dt b (P.lift y)))
  rw [ip_comm,← P.dual,← Q.dual,dot_comm (P.lift y),G.dual_D]

theorem eval_pair (P Q : Plane) (x y : Point) :
    evaluate (coordMatrix (pair P Q)) x y = dot (P.lift (number x)) (Q.lift (number y)) :=
  (coord_eval _ _ _).trans (P.dual _ _).symm

theorem eval_transfer {U : Gate} (G : Chart U) (P Q : Plane) (b : Bool) (x y : Point) :
    let v := P.lift (number x)
    let w := Q.lift (number y)
    evaluate (coordMatrix (transfer G P Q b)) x y =
      sign b/2*dot v w - G.κ b*G.moving.area v w := by
  rw [coord_eval]
  change ip _ (P.coord (G.D b (Q.lift _))) = _
  have h (v w : V) : dot v (G.moving.rot w) = -G.moving.area v w := by
    rw [dot_comm,G.moving.rot_skew]
    rw [dot_comm,Plane.rot,G.moving.dual,Plane.area]
  rw [← P.dual,G.D_eq,dot_add',dot_smul',dot_smul',h]
  ring

variable {W S R : Gate} (G : Chart W) (H : Chart S) (K : Chart R)

theorem absent_simple (no : ¬ representatives W S R) :
    G.s ≠ 0 ∧ H.s ≠ 0 ∧ K.s ≠ 0 :=
  ⟨fun h => no (repeated_representatives G H K h),
    fun h => no (repeated_representatives H K G h).cycle.cycle,
    fun h => no (repeated_representatives K G H h).cycle⟩

theorem absent_pair (no : ¬ representatives W S R) (x y : Point)
    (hx : NonzeroPoint x) (hy : NonzeroPoint y) :
    let v := H.moving.lift (number x)
    let w := K.moving.lift (number y)
    ¬ (dot v w = 0 ∧ G.moving.area v w = 0) := by
  let v := H.moving.lift (number x)
  let w := K.moving.lift (number y)
  have lift_ne (P : Plane) (z : ℂ) (nz : z ≠ 0) : P.lift z ≠ 0 := by
    intro h
    have eq := P.project z
    rw [h,map_zero] at eq
    exact nz eq.symm
  change ¬ (dot v w = 0 ∧ G.moving.area v w = 0)
  rintro ⟨q,d⟩
  obtain ⟨u,nu,uv,uw⟩ := line_from_area d
  apply no
  refine ⟨G.moving.lift u,v,w,lift_ne _ _ nu,
    lift_ne _ _ (number_nz.mpr hx),lift_ne _ _ (number_nz.mpr hy),
    G.opposed_moving u,H.opposed_moving _,K.opposed_moving _,?_,q,?_⟩
  · rw [G.moving.dual]; exact uv
  · rw [dot_comm,G.moving.dual]; exact uw

theorem pencil_division (no : ¬ representatives W S R) (b : Bool)
    (x y : Point) (hx : NonzeroPoint x) (hy : NonzeroPoint y) :
    ¬ (evaluate (coordMatrix (transfer G H.moving K.moving b)) x y = 0 ∧
       evaluate (coordMatrix (pair H.moving K.moving)) x y = 0) := by
  rintro ⟨t,q⟩
  rw [eval_transfer] at t
  rw [eval_pair] at q
  rw [q,mul_zero,zero_sub,neg_eq_zero] at t
  have pos := G.κ_pos (absent_simple G H K no).1 b
  exact absent_pair G H K no x y hx hy ⟨q,(mul_eq_zero.mp t).resolve_left pos.ne'⟩

theorem both_division (no : ¬ representatives W S R)
    (x y : Point) (hx : NonzeroPoint x) (hy : NonzeroPoint y) :
    ¬ (evaluate (coordMatrix (transfer G H.moving K.moving false)) x y = 0 ∧
       evaluate (coordMatrix (transfer G H.moving K.moving true)) x y = 0) := by
  rintro ⟨lo,hi⟩
  rw [eval_transfer] at lo hi
  simp only [sign,Bool.false_eq_true,↓reduceIte] at lo hi
  have pos (b) := G.κ_pos (absent_simple G H K no).1 b
  let v := H.moving.lift (number x)
  let w := K.moving.lift (number y)
  have z : (G.κ false + G.κ true) * G.moving.area v w = 0 := by
    dsimp only [v,w]
    linarith only [lo,hi]
  have d := (mul_eq_zero.mp z).resolve_left (add_pos (pos false) (pos true)).ne'
  apply absent_pair G H K no x y hx hy
  refine ⟨?_,d⟩
  dsimp only [v,w] at d
  rw [d,mul_zero,sub_zero] at hi
  linarith only [hi]

/-- The two signed transfers are independent combinations of the original
    forms.  Their determinants have the same nonzero sign. -/
theorem choose_sign (no : ¬ representatives W S R) :
    ∃ b : Bool, sign b * det (coordMatrix (transfer G H.moving K.moving b)) < 0 := by
  let M := coordMatrix (transfer G H.moving K.moving false)
  let N := coordMatrix (transfer G H.moving K.moving true)
  have pencil := division_implies_nonvanishing M N (both_division G H K no)
  have ne : det M ≠ 0 := by
    simpa [det,combine] using pencil 1 0 (Or.inl one_ne_zero)
  rcases lt_or_gt_of_ne ne with neg | pos
  · have n : det N < 0 := by
      simpa [det,shift] using sign_of_nonvanishing_pencil M N neg pencil 0
    exact ⟨true,by simpa [sign] using n⟩
  · exact ⟨false,by simpa [sign] using pos⟩

end
#print axioms choose_sign
end LOCC.Six
