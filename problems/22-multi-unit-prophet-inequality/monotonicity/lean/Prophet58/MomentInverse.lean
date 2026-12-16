import Prophet58.MomentJet

/-! The reciprocal calculation uses the identity
1/x = t(2-tx) + (1-tx)^2/x for any real t. Only the sign of
the certified lower bound is required. -/
namespace Prophet58.Moment.Jet
noncomputable section

variable {p : Square} {a b : Jet} {x y : ℝ}

theorem Fits.widen (f : Fits p a x) {r : ℤ} (h : |(S:ℝ)*(y-x)| ≤ r) :
    Fits p (a.widen r) y := by
  unfold Fits
  change |(S:ℝ)*y-line p a| ≤ ((a.error+r:ℤ):ℝ)
  rw [Int.cast_add,show (S:ℝ)*y-line p a = ((S:ℝ)*x-line p a)+S*(y-x) by ring]
  exact (abs_add_le _ _).trans (add_le_add f h)

theorem remainder (f : Fits p a x) (h : a.passes = true) (g : Fits p b y) :
    |(S:ℝ)*(y^2/x)| ≤ ((b.size*b.size/a.lower+1:ℤ):ℝ) := by
  have q := f.positive h
  have hp : 0 < a.lower := of_decide_eq_true h
  have l : (0:ℝ) < a.lower := Int.cast_pos.mpr hp
  have u := (quotient (b.size*b.size) a.lower hp).2
  rw [Int.cast_mul] at u
  rw [Int.cast_add,Int.cast_one]
  have a0 := realS
  rw [abs_of_nonneg (show 0 ≤ (S:ℝ)*(y^2/x) by positivity)]
  have e := mul_self_le_mul_self (abs_nonneg _) g.absolute
  rw [← sq,sq_abs] at e
  rw [show (S:ℝ)*(y^2/x)=((S:ℝ)*y)^2/((S:ℝ)*x) by field_simp;ring]
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg _) l f.lb)
  exact (div_le_iff₀ l).mpr (e.trans u)

theorem Fits.inverse (f : Fits p a x) (h : a.passes = true) :
    Fits p a.inv x⁻¹ := by
  let t := flat (S*S/a.c)
  let z : ℝ := ((S*S/a.c:ℤ):ℝ)/S
  have g : Fits p t z := exact_center _ _
  have u := (base p 1).sub (g.mul f)
  have v := g.mul ((base p 1).add u)
  have xp := f.positive h
  push_cast at u v
  apply v.widen
  rw [show x⁻¹-z*(1+(1-z*x))=(1-z*x)^2/x by field_simp;ring]
  exact remainder f h u

end
end Prophet58.Moment.Jet
