import Prophet58.BoundaryGeomEnds
import Prophet58.BoundaryGeomReserve
import Prophet58.PolarTree

/-! A bound on every finite cutoff policy. Selections keep the rejection
budget unchanged. Only the second continuation draws on the reserve. -/
namespace Prophet58.Geom
noncomputable section
open Gate
set_option maxHeartbeats 800000

variable {q t y z : ℝ} {m b j : ℕ} (hq : 0 ≤ q) (hu : q < 1)
include hq hu

private theorem vacant (ht : 0 ≤ t) (m b : ℕ) (x v : ℝ) :
    0 ≤ t*frozen q (model m) b v + fund m q t b x v :=
  add_nonneg (mul_nonneg ht ((le_max_left (0:ℝ) v).trans
    (stop hq hu (model_nn m) b v))) ((le_max_left _ _).trans (afford m hq t b x v))

theorem controlled (ht : 0 ≤ t) (h : Pay m q j b y z) (hb : b ≤ m+2) (v : ℝ) :
    t*z ≤ t*frozen q (model m) b v + fund m q t b (y-b) v := by
  induction h generalizing v with
  | empty =>
    rw [mul_zero]
    exact vacant hq hu ht _ _ _ _
  | endtime j y =>
    rw [Nat.cast_zero,sub_zero]
    have a := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans
      (stop hq hu (model_nn m) 0 v)) ht
    have d := (le_max_right _ _).trans (afford m hq t 0 y v)
    linarith only [a,d]
  | clip =>
    rw [mul_zero]
    exact vacant hq hu ht _ _ _ _
  | @node j b p w l r hp hc hw hw' _ _ ih ir =>
    have left := ih hb (v-(1-p)*model m (b+1))
    have right := ir (by omega) (v+p*model m (b+1))
    have a := mix_mono hp (hc.trans hu.le) left right
    have d := cover hp hc hu.le hw hw' hb v t
    have e := mul_le_mul_of_nonneg_left (conditional hq hu (model_nn m) hp hc b v) ht
    unfold mix at a d ⊢
    linarith only [a,d,e]

def root (m : ℕ) (q : ℝ) := frozen q (model m) (m+2) 0

def risk (m : ℕ) (q : ℝ) := 2*q*squares m (m+2)*(1+((m:ℝ)+2)*q)

omit hq hu in
theorem fund_root (m : ℕ) (q t : ℝ) : fund m q t (m+2) 0 0 = t^2/16+risk m q := by
  unfold fund risk reserve
  push_cast
  ring

theorem upper_t (ht : 0 ≤ t) (h : Pay m q j (m+2) ((m:ℝ)+2) z) :
    t*z ≤ t*root m q+t^2/16+risk m q := by
  have a := controlled hq hu ht h le_rfl 0
  rw [Nat.cast_add,Nat.cast_ofNat,sub_self,fund_root,← add_assoc] at a
  exact a

end
end Prophet58.Geom
