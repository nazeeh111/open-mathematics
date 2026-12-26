import Prophet58.BoundaryGeomUpper
import Prophet58.BoundaryGeomTail

/-! A policy attaining the complementary bound. It uses exactly
the constant upper action until clipping, exhaustion or the forced suffix. -/
namespace Prophet58.Geom
noncomputable section
open Gate
set_option maxHeartbeats 900000

def Bids (m : ℕ) (q : ℝ) (j b : ℕ) (y : ℝ) : Prop :=
  ∃ z, Pay m q j b y z ∧ ∀ (t : ℝ), 0 ≤ t → ∀ v,
    t*frozen q (model m) b v ≤
    t*z + fund m q (-t) b (y-b) v + t*((m:ℝ)+2)*overrun q j b

variable {q y w : ℝ} {m b j : ℕ} (hq : 0 ≤ q) (hu : q < 1)
include hq hu

private theorem terminal {z : ℝ} (h : Pay m q j b y z)
    (hz : 0 ≤ z) (hy : y-b+(b:ℝ)*q ≤ z+((m:ℝ)+2)*overrun q j b) :
    Bids m q j b y := by
  refine ⟨z,h,?_⟩
  intro t ht v
  have ca := mul_le_mul_of_nonneg_left (ceiling hq hu (model_nn m) (model_le m) b v) ht
  refine ca.trans ?_
  rw [mul_max_of_nonneg _ _ ht,mul_zero]
  have ov := overrun_nn hq hu j b
  have a := afford m hq (-t) b (y-b) v
  obtain ⟨a0,a1⟩ := max_le_iff.mp a
  exact max_le (by positivity) (by linarith only [a1,mul_le_mul_of_nonneg_left hy ht])

private theorem bid_step (hw : 0 ≤ w) (hu' : w ≤ (m:ℝ)+2) (hb : b+1 ≤ m+2)
    (left : Bids m q j (b+1) w) (right : Bids m q (j+1) b (feedback m w)) :
    Bids m q (j+1) (b+1) (req q w (feedback m w)) := by
  obtain ⟨l,hl,ih⟩ := left
  obtain ⟨r,hr,ir⟩ := right
  refine ⟨_,.node hq le_rfl hw hu' hl hr,?_⟩
  intro t ht v
  have a := mix_mono hq hu.le (ih t ht (v-(1-q)*model m (b+1)))
    (ir t ht (v+q*model m (b+1)))
  have d := cover hq le_rfl hu.le hw hu' hb v (-t)
  rw [overrun,← constant hq hu (model_nn m) b v]
  unfold mix at a d ⊢
  linarith only [a,d]

theorem bid (j : ℕ) (hy : 0 ≤ y) (hm : y ≤ (m:ℝ)+2) (hb : b ≤ m+2) :
    Bids m q j b y := by
  induction j generalizing b y with
  | zero =>
    apply terminal hq hu (.empty b y) le_rfl
    rw [overrun]
    linarith only [hm,mul_le_of_le_one_right (Nat.cast_nonneg b) hu.le]
  | succ j ih =>
    induction b generalizing y with
    | zero =>
      apply terminal hq hu (.endtime j y) hy
      simp only [overrun,Nat.cast_zero,sub_zero,zero_mul,mul_zero,add_zero,le_refl]
    | succ b ir =>
      rcases lt_or_ge y (1-q) with h|h
      · apply terminal hq hu (.clip j b hq le_rfl h) le_rfl
        have c := overrun_nn hq hu (j+1) (b+1)
        have a := mul_nonneg (by positivity : 0 ≤ (m:ℝ)+2) c
        rw [Nat.cast_succ]
        linarith only [a,h,mul_le_of_le_one_right (Nat.cast_nonneg b) hu.le]
      obtain ⟨d,hd,e⟩ := solve_incoming m h hm
      rw [incoming,← feedback_at m hd.1] at e
      obtain ⟨hw,hw'⟩ := take_range m hd
      obtain ⟨hz,hz'⟩ := pass_range m hd
      rw [← e]
      apply bid_step hq hu hw hw' hb (ih hw hw' hb)
      rw [feedback_at m hd.1]
      exact ir hz (by linarith only [hz']) (by omega)

theorem lower_t (j m : ℕ) :
    ∃ z ∈ attainable j m q, ∀ t : ℝ, 0 ≤ t →
      t*root m q ≤ t*z+t^2/16+risk m q+t*((m:ℝ)+2)*overrun q j (m+2) := by
  obtain ⟨z,hz,h⟩ := bid hq hu j (by positivity : 0 ≤ (m:ℝ)+2) le_rfl le_rfl
  refine ⟨z,hz,?_⟩
  intro t ht
  have a := h t ht 0
  rw [Nat.cast_add,Nat.cast_ofNat,sub_self,fund_root,neg_sq,← add_assoc] at a
  exact a

end
end Prophet58.Geom
