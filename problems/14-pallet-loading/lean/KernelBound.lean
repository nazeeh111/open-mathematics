import KernelPlan
import ColumnTracks

/-! A direct case distinction after the change of sides. If both
walls are at least three tile-area periods, long boards are decided
by the formalized long-strip theorem. Otherwise a moderately bounded
number of periods still controls the reduced count. -/

namespace PalletLoading.Waste
open Lines Grids

variable {K : ℕ} {P : Board} {p : Plan}

/-- This condition is computable before changing sides. -/
def Board.Range (P : Board) (K : ℕ) : Prop :=
  let v := P.a*P.b
  (3≤P.W/v ∧ 3≤P.H/v) ∨ (P.W/v≤(6*K)^2 ∧ P.H/v≤(6*K)^2)

def Board.Long (P : Board) : Prop :=
  let v := P.a*P.b
  3≤P.W/v ∧ 3≤P.H/v ∧ (30*P.a≤P.W/v ∨ 30*P.a≤P.H/v)

def Board.Easy (P : Board) (K : ℕ) : Prop :=
  P.a=P.b ∨ (P.Long ∧ bar P.W P.H P.a≤K ∧ bar P.W P.H P.b≤K)

instance (P : Board) (K : ℕ) : Decidable (P.Easy K) := by
  unfold Board.Easy Board.Long
  dsimp only
  infer_instance

theorem Plan.range (hk : 0<K) (h : P.Ok K) (ok : p.Valid P K) (r : P.Range K) :
    (p.result P K).Range K := by
  obtain ⟨_,_,x,y,_⟩ := p.spec hk h ok
  unfold Board.Range at *
  simpa only [x,y] using r

theorem Board.easy_fits (h : P.Ok K) (quick : P.Easy K) : P.Fits := by
  obtain ⟨_,_,ha,ab,cop,_,area⟩ := h
  have hb := ha.trans_le ab
  by_cases eq : P.a=P.b
  · have one := cop.gcd_eq_one
    rw [eq,Nat.gcd_self] at one
    have full : Cert P.W P.H P.a P.b 1 (P.W*P.H) :=
      Grids.one ⟨0,0,P.W,P.H⟩ (Or.inl ⟨by rw [eq,one]; exact one_dvd _,
        by rw [one]; exact one_dvd _⟩) ⟨by simp,by simp⟩
    exact (full.weaken (le_refl 1) (show P.n*(P.a*P.b)≤P.W*P.H by omega)).sound ha hb
  obtain ⟨big,lo,hi⟩ := quick.resolve_left eq
  have distinct : P.a<P.b := by omega
  have pos := Nat.mul_pos ha hb
  obtain ⟨x,y,z⟩ := big
  have first := (Nat.le_div_iff_mul_le pos).mp x
  have second := (Nat.le_div_iff_mul_le pos).mp y
  have height : P.a*P.b+2*Fronts.conductor P.a P.b ≤ min P.W P.H := by
    have le : Fronts.conductor P.a P.b≤P.a*P.b :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    omega
  have width : 30*P.a*(P.a*P.b) ≤ max P.W P.H := by
    rcases z with z|z
    · exact ((Nat.le_div_iff_mul_le pos).mp z).trans (le_max_left _ _)
    · exact ((Nat.le_div_iff_mul_le pos).mp z).trans (le_max_right _ _)
  apply Fronts.sorted_iff.mpr
  rw [min_eq_left ab,max_eq_right ab]
  apply (Fronts.long_exact ha distinct cop height width).mpr
  rcases le_total P.H P.W with order|order
  · rw [max_eq_left order,min_eq_right order]
    omega
  · rw [max_eq_right order,min_eq_left order,mul_comm P.H P.W]
    have turn (m) : bar P.H P.W m=bar P.W P.H m := by
      unfold bar
      rw [mul_comm (P.H%m),mul_comm (m-P.H%m)]
    rw [turn,turn]
    omega

private theorem cross_count {W H a b n u v : ℕ} (pos : 0<a*b)
    (area : W*H=n*(a*b)+K) (x : W/(a*b)<u) (y : H/(a*b)<v) :
    n≤u*v*(a*b) := by
  have g := (Nat.div_lt_iff_lt_mul pos).mp x
  have h := (Nat.div_lt_iff_lt_mul pos).mp y
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ W*H := by omega
    _ ≤ u*(a*b)*(v*(a*b)) := Nat.mul_le_mul g.le h.le
    _ = u*v*(a*b)*(a*b) := by ring

def budget (K : ℕ) := 900*(6*K)^4

/-- In the specified range every affirmative request outside the
arithmetic cases has a reduced count bounded by a quartic in K. -/
theorem Board.bound (h : P.Ok K) (size : P.b≤6*K) (r : P.Range K)
    (fits : P.Fits) (hard : ¬P.Easy K) : P.n≤budget K := by
  obtain ⟨_,_,ha,ab,_,_,area⟩ := h
  have hb := ha.trans_le ab
  have pos := Nat.mul_pos ha hb
  have lo := bar_lower fits area (Or.inl rfl) ha
  have hi := bar_lower fits area (Or.inr rfl) hb
  have notbig : ¬P.Long := fun g => hard (Or.inr ⟨g,lo,hi⟩)
  let U := 6*K
  have sma : P.a≤U := ab.trans size
  have sm : P.a*P.b≤U^2 := by rw [pow_two]; exact Nat.mul_le_mul sma size
  have lim : 1≤U^2 := pos.trans_le sm
  have short :
      (P.W/(P.a*P.b)<3 ∧ P.H/(P.a*P.b)<U^2+1) ∨
      (P.H/(P.a*P.b)<3 ∧ P.W/(P.a*P.b)<U^2+1) ∨
      (P.W/(P.a*P.b)<30*U ∧ P.H/(P.a*P.b)<30*U) := by
    unfold Long at notbig
    unfold Range at r
    dsimp only at notbig r
    unfold U at *
    omega
  have big : 3*(U^2+1)*(P.a*P.b)≤budget K := by
    calc
      _ ≤ 3*(2*U^2)*U^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) sm
      _ = 6*U^4 := by ring
      _ ≤ 900*U^4 := Nat.mul_le_mul_right _ (by decide)
  rcases short with ⟨x,y⟩|⟨y,x⟩|⟨x,y⟩
  · exact (cross_count pos area x y).trans big
  · rw [mul_comm 3] at big
    exact (cross_count pos area x y).trans big
  · calc
      _ ≤ 30*U*(30*U)*(P.a*P.b) := cross_count pos area x y
      _ ≤ 30*U*(30*U)*U^2 := Nat.mul_le_mul_left _ sm
      _ = 900*U^4 := by ring

#print axioms Plan.range
#print axioms Board.easy_fits
#print axioms Board.bound
end PalletLoading.Waste
