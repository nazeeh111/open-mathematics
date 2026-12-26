import Prophet58.BoundaryTest
import Prophet58.BoundarySound
import Prophet58.BoundaryLines1
import Prophet58.BoundaryLines2
import Prophet58.BoundaryLines3
import Prophet58.BoundaryLines4

/-! Strict counterexamples to the free comparison at the small
rejection budgets. These inequalities concern an auxiliary cost. -/
namespace Prophet58.Boundary
noncomputable section
open Affine Calibration
open Affine.Grid (Sufficient Eligible)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem refute {k m q j b x B : ℕ} (hq : q < D) (hb : b ≤ m+2)
    (h : Good (m+2) q (j+1) b x B)
    (fee : Moment.estimate k (m+2) ≤
      (m+2:ℝ)*(1-Moment.estimate k (m+2)/k)*betaTail (k-1) (m+2) (prob q))
    (gain : allowed k (m+2) < unit x*b-unit B) : ¬ Sufficient k (m+2) := by
  have hu : prob q < 1 := (div_lt_one Dpos).mpr (Nat.cast_lt.mpr hq)
  have a : Eligible k (m+2) (prob q) := by
    refine ⟨ppos _,hu,?_⟩
    simpa only [Nat.cast_add,Nat.cast_ofNat] using fee
  intro ok
  have e := ok (prob q) a (j+1)
  rw [Nat.add_sub_cancel] at e
  push_cast at e
  exact not_lt.mpr e (gain.trans_le (pay hq.le le_rfl hu.le h hb))

theorem rejects4_15 : ¬ Sufficient 4 15 := by
  have eo : Moment.estimate 4 15 < 34684664/100000000 ∧
      allowed 4 15 < unit 524546691527*9-unit 4378260504073 := by
    let Z := size 4 15
    have h : Z^2 = (4:ℝ)*15/(4+15) := Real.sq_sqrt (by norm_num)
    have g := congrArg (fun z : ℝ => z*Z) h
    have le : Z < 177704664/100000000 := by
      unfold Z size
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 177704664/100000000)]
      norm_num
    unfold allowed unit S
    change Z*Moment.target (Z/15) (Z/4) < _ ∧
      Z*Moment.target (Z/15) (Z/4)-Z/400 < _
    unfold Moment.target
    push_cast
    constructor <;> linarith only [h,g,le]
  have price : 34684664/100000000 ≤
      15*(1-34684664/100000000/4)*betaTail 3 15 (prob 1580612) := by
    have e := Affine.Grid.exact_mass 3 15 395153 (by decide)
    rw [show (↑(395153:ℕ):ℝ)/Affine.Grid.P = prob 1580612 by norm_num [Affine.Grid.P,prob,D]] at e
    have h : 138738656*Affine.Grid.den 3 15+5479730040*Affine.Grid.filled 3 395153 15 ≤
        5479730040*Affine.Grid.den 3 15 := by decide +kernel
    have hz : 138738656*(Affine.Grid.den 3 15:ℝ)+5479730040*Affine.Grid.filled 3 395153 15 ≤
        5479730040*(Affine.Grid.den 3 15:ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (Affine.Grid.positive_den 3 15)
    linarith only [e,hz]
  apply refute (j:=21) (m:=13) (by decide : 1580612 < D)
    (by decide : 9 ≤ 13+2) tree4_15
  · have n := tail_nonneg (k:=3) (m:=15)
      (p:=prob 1580612) ⟨ppos _,pmax (by decide)⟩
    norm_num only [Nat.cast_ofNat] at *
    exact eo.1.le.trans (price.trans
      (mul_le_mul_of_nonneg_right (by linarith only [eo.1]) n))
  · norm_num only [Nat.cast_ofNat]
    exact eo.2

theorem rejects4_16 : ¬ Sufficient 4 16 := by
  have eo : Moment.estimate 4 16 < 35045474/100000000 ∧
      allowed 4 16 < unit 516453279474*10-unit 4816386926456 := by
    let Z := size 4 16
    have h : Z^2 = (4:ℝ)*16/(4+16) := Real.sq_sqrt (by norm_num)
    have g := congrArg (fun z : ℝ => z*Z) h
    have le : Z < 178885439/100000000 := by
      unfold Z size
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 178885439/100000000)]
      norm_num
    unfold allowed unit S
    change Z*Moment.target (Z/16) (Z/4) < _ ∧
      Z*Moment.target (Z/16) (Z/4)-Z/400 < _
    unfold Moment.target
    push_cast
    constructor <;> linarith only [h,g,le]
  have price : 35045474/100000000 ≤
      16*(1-35045474/100000000/4)*betaTail 3 16 (prob 1523528) := by
    have e := Affine.Grid.exact_mass 3 16 380882 (by decide)
    rw [show (↑(380882:ℕ):ℝ)/Affine.Grid.P = prob 1523528 by norm_num [Affine.Grid.P,prob,D]] at e
    have h : 140181896*Affine.Grid.den 3 16+5839272416*Affine.Grid.filled 3 380882 16 ≤
        5839272416*Affine.Grid.den 3 16 := by decide +kernel
    have hz : 140181896*(Affine.Grid.den 3 16:ℝ)+5839272416*Affine.Grid.filled 3 380882 16 ≤
        5839272416*(Affine.Grid.den 3 16:ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (Affine.Grid.positive_den 3 16)
    linarith only [e,hz]
  apply refute (j:=26) (m:=14) (by decide : 1523528 < D)
    (by decide : 10 ≤ 14+2) tree4_16
  · have n := tail_nonneg (k:=3) (m:=16)
      (p:=prob 1523528) ⟨ppos _,pmax (by decide)⟩
    norm_num only [Nat.cast_ofNat] at *
    exact eo.1.le.trans (price.trans
      (mul_le_mul_of_nonneg_right (by linarith only [eo.1]) n))
  · norm_num only [Nat.cast_ofNat]
    exact eo.2

theorem rejects4_17 : ¬ Sufficient 4 17 := by
  have eo : Moment.estimate 4 17 < 35370009/100000000 ∧
      allowed 4 17 < unit 526934780219*11-unit 5443036076785 := by
    let Z := size 4 17
    have h : Z^2 = (4:ℝ)*17/(4+17) := Real.sq_sqrt (by norm_num)
    have g := congrArg (fun z : ℝ => z*Z) h
    have le : Z < 179947083/100000000 := by
      unfold Z size
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 179947083/100000000)]
      norm_num
    unfold allowed unit S
    change Z*Moment.target (Z/17) (Z/4) < _ ∧
      Z*Moment.target (Z/17) (Z/4)-Z/400 < _
    unfold Moment.target
    push_cast
    constructor <;> linarith only [h,g,le]
  have price : 35370009/100000000 ≤
      17*(1-35370009/100000000/4)*betaTail 3 17 (prob 1470712) := by
    have e := Affine.Grid.exact_mass 3 17 367678 (by decide)
    rw [show (↑(367678:ℕ):ℝ)/Affine.Grid.P = prob 1470712 by norm_num [Affine.Grid.P,prob,D]] at e
    have h : 141480036*Affine.Grid.den 3 17+6198709847*Affine.Grid.filled 3 367678 17 ≤
        6198709847*Affine.Grid.den 3 17 := by decide +kernel
    have hz : 141480036*(Affine.Grid.den 3 17:ℝ)+6198709847*Affine.Grid.filled 3 367678 17 ≤
        6198709847*(Affine.Grid.den 3 17:ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (Affine.Grid.positive_den 3 17)
    linarith only [e,hz]
  apply refute (j:=31) (m:=15) (by decide : 1470712 < D)
    (by decide : 11 ≤ 15+2) tree4_17
  · have n := tail_nonneg (k:=3) (m:=17)
      (p:=prob 1470712) ⟨ppos _,pmax (by decide)⟩
    norm_num only [Nat.cast_ofNat] at *
    exact eo.1.le.trans (price.trans
      (mul_le_mul_of_nonneg_right (by linarith only [eo.1]) n))
  · norm_num only [Nat.cast_ofNat]
    exact eo.2

theorem rejects5_17 : ¬ Sufficient 5 17 := by
  have eo : Moment.estimate 5 17 < 37464854/100000000 ∧
      allowed 5 17 < unit 526776187951*11-unit 5424271393688 := by
    let Z := size 5 17
    have h : Z^2 = (5:ℝ)*17/(5+17) := Real.sq_sqrt (by norm_num)
    have g := congrArg (fun z : ℝ => z*Z) h
    have le : Z < 196561349/100000000 := by
      unfold Z size
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 196561349/100000000)]
      norm_num
    unfold allowed unit S
    change Z*Moment.target (Z/17) (Z/5) < _ ∧
      Z*Moment.target (Z/17) (Z/5)-Z/400 < _
    unfold Moment.target
    push_cast
    constructor <;> linarith only [h,g,le]
  have price : 37464854/100000000 ≤
      17*(1-37464854/100000000/5)*betaTail 4 17 (prob 1620256) := by
    have e := Affine.Grid.exact_mass 4 17 405064 (by decide)
    rw [show (↑(405064:ℕ):ℝ)/Affine.Grid.P = prob 1620256 by norm_num [Affine.Grid.P,prob,D]] at e
    have h : 187324270*Affine.Grid.den 4 17+7863097482*Affine.Grid.filled 4 405064 17 ≤
        7863097482*Affine.Grid.den 4 17 := by decide +kernel
    have hz : 187324270*(Affine.Grid.den 4 17:ℝ)+7863097482*Affine.Grid.filled 4 405064 17 ≤
        7863097482*(Affine.Grid.den 4 17:ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ (Affine.Grid.positive_den 4 17)
    linarith only [e,hz]
  apply refute (j:=37) (m:=15) (by decide : 1620256 < D)
    (by decide : 11 ≤ 15+2) tree5_17
  · have n := tail_nonneg (k:=4) (m:=17)
      (p:=prob 1620256) ⟨ppos _,pmax (by decide)⟩
    norm_num only [Nat.cast_ofNat] at *
    exact eo.1.le.trans (price.trans
      (mul_le_mul_of_nonneg_right (by linarith only [eo.1]) n))
  · norm_num only [Nat.cast_ofNat]
    exact eo.2

theorem four_obstructions {k M : ℕ} (hu : M ≤ 17)
    (h : Affine.Grid.Obstruction k M) : ¬ Sufficient k M := by
  rcases h with ⟨rfl,l⟩|⟨rfl,rfl⟩
  · interval_cases M
    · exact rejects4_15
    · exact rejects4_16
    · exact rejects4_17
  exact rejects5_17

end
end Prophet58.Boundary
