import MarkedFlip

/-!
Lifting the projected crossing. Positive ray parameters suffice. A
support through the old edge determines the sign of the apex weight,
including the equality case when both triangles lie in the same facet.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

def rayPoint (p a : Space) (s : ℝ) := p + s • (a - p)

/-- The four projected points, each on its ray from p, have crossing
open diagonals. Common-plane coordinates need not be chosen. -/
def ProjectedCross (p a b c d : Space) : Prop :=
  ∃ sa sb sc sd : ℝ, 0 < sa ∧ 0 < sb ∧ 0 < sc ∧ 0 < sd ∧
    (openSegment ℝ (rayPoint p a sa) (rayPoint p b sb) ∩
     openSegment ℝ (rayPoint p c sc) (rayPoint p d sd)).Nonempty

variable {p a b c d : Space}

/-- In homogeneous coordinates the open diagonal parameters are
multiplied by the corresponding positive ray parameters. -/
private theorem ProjectedCross.radial (cross : ProjectedCross p a b c d) :
    ∃ A B C D : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      A • (a-p) + B • (b-p) = C • (c-p) + D • (d-p) := by
  obtain ⟨sa,sb,sc,sd,ha,hb,hc,hd,x,⟨u,v,hu,hv,uv,e⟩,r,t,hr,ht,rt,e'⟩ := cross
  refine ⟨u*sa,v*sb,r*sc,t*sd,mul_pos hu ha,mul_pos hv hb,mul_pos hr hc,mul_pos ht hd,?_⟩
  funext i
  have h := congrFun (e.trans e'.symm) i
  simp only [rayPoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h - p i * uv + p i * rt

/-- A single supporting plane suffices. An exposing plane for ab may
be used, but the support of the host triangle abc also works. -/
theorem ProjectedCross.signed (cross : ProjectedCross p a b c d)
    (full : affineSpan ℝ ({p,a,b,c,d} : Set Space) = ⊤)
    (L : Space →ₗ[ℝ] ℝ) (off : L p < L a) (edge : L b = L a)
    (belowC : L c ≤ L a) (belowD : L d ≤ L a) :
    ∃ w, Signed (points p a b c d) w ∧ (w 0 = 0 ↔ L c = L a ∧ L d = L a) := by
  obtain ⟨A,B,C,D,ha,hb,hc,hd,h⟩ := cross.radial
  let α := C+D-(A+B)
  have supports := congrArg L h
  simp only [map_add, map_smul, map_sub, smul_eq_mul, edge] at supports
  have gap : α * (L a-L p) = C*(L a-L c) + D*(L a-L d) := by
    dsimp [α]
    linear_combination -supports
  have c0 := mul_nonneg hc.le (sub_nonneg.mpr belowC)
  have d0 := mul_nonneg hd.le (sub_nonneg.mpr belowD)
  have apex : 0 ≤ α := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr off)
    rw [zero_mul, gap]
    exact add_nonneg c0 d0
  have zero : α = 0 ↔ L c = L a ∧ L d = L a := by
    constructor
    · intro hz
      rw [hz, zero_mul] at gap
      have ch : C * (L a-L c) = 0 := by linarith only [gap, c0, d0]
      have dh : D * (L a-L d) = 0 := by linarith only [gap, c0, d0]
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp ch).resolve_left hc.ne')).symm,
        (sub_eq_zero.mp ((mul_eq_zero.mp dh).resolve_left hd.ne')).symm⟩
    · rintro ⟨ce,de⟩
      rw [ce, de, sub_self, mul_zero, mul_zero, add_zero] at gap
      exact (mul_eq_zero.mp gap).resolve_right (sub_pos.mpr off).ne'
  refine ⟨![α,A,B,-C,-D], ⟨⟨by rw [points_range, full], ?_, ?_⟩, apex, ha, hb,
    neg_neg_of_pos hc, neg_neg_of_pos hd⟩, zero⟩
  · simp [α, Fin.sum_univ_succ]
    ring
  · funext i
    have e := congrFun h i
    simp [points, α, Fin.sum_univ_succ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    linear_combination e

/-- True-edge case. One strict inequality already forces the
three-cell traversal, even if the other endpoint lies on the plane. -/
theorem projected_strict (full : affineSpan ℝ ({p,a,b,c,d} : Set Space) = ⊤)
    (cross : ProjectedCross p a b c d) (L : Space →ₗ[ℝ] ℝ)
    (off : L p < L a) (edge : L b = L a) (belowC : L c ≤ L a) (belowD : L d ≤ L a)
    (strict : L c < L a ∨ L d < L a) :
    Exchange (points p a b c d) (around (points p a b c d)) := by
  obtain ⟨w,s,zero⟩ := cross.signed full L off edge belowC belowD
  refine s.strict (lt_of_le_of_ne s.apex ?_)
  intro h
  obtain ⟨ce,de⟩ := zero.mp h.symm
  exact strict.elim (fun lt => lt.ne ce) (fun lt => lt.ne de)

/-- Facet-diagonal case. Tightness of both remaining vertices
forces the middle cell to disappear. -/
theorem projected_diagonal (full : affineSpan ℝ ({p,a,b,c,d} : Set Space) = ⊤)
    (cross : ProjectedCross p a b c d) (L : Space →ₗ[ℝ] ℝ)
    (off : L p < L a) (edge : L b = L a) (onC : L c = L a) (onD : L d = L a) :
    Exchange (points p a b c d) (switched (points p a b c d)) := by
  obtain ⟨w,s,zero⟩ := cross.signed full L off edge onC.le onD.le
  exact s.flat (zero.mpr ⟨onC,onD⟩)

end PolytopeGeometry.MarkedFlip
