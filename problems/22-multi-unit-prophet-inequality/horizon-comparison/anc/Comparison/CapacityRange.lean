import Comparison.CapacityPrice

/-! One table, two endpoint comparisons. The interval in the number
of places is closed. No integer in its interior needs a separate test. -/
namespace Prophet58.Capacity
open Affine
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 6100

variable {K A B P L U s F R μ x y z p : ℝ} {j : ℕ}

theorem weights (a : x ≤ y) (b : y ≤ z) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = atWeight t x z := by
  rcases (a.trans b).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by simp [atWeight,le_antisymm a (b.trans e.ge)]⟩
  have h := sub_pos.mpr e
  refine ⟨(y-x)/(z-x),div_nonneg (sub_nonneg.mpr a) h.le,?_,?_⟩
  · rw [div_le_one h]
    linarith only [b]
  unfold atWeight
  field_simp
  ring

def expense (R μ P F s K X : ℝ) (j : ℕ) :=
  F + s*size K P + unitPrice R μ P K j*(K-X)

structure Span (R μ P F s A B L U : ℝ) (j : ℕ) : Prop where
  positive : 0 < A
  first : L ≤ Moment.estimate A P
  last : U ≤ Moment.estimate B P
  nonneg : 0 ≤ A-L
  order : A-L ≤ B-U
  floor : s*size A P ≤ L
  ceiling : s*size B P ≤ U
  left : expense R μ P F s A L j ≤ L
  right : expense R μ P F s B U j ≤ U

theorem Span.interpolate (c : Span R μ P F s A B L U j)
    (r : 0 < R) (q : 0 ≤ μ) (m : (j:ℝ) < P) (a : A ≤ K) (b : K ≤ B) :
    s*size K P ≤ Moment.estimate K P ∧
    expense R μ P F s K (Moment.estimate K P) j ≤ Moment.estimate K P := by
  have lp := c.positive
  have kp := lp.trans_le a
  have up := kp.trans_le b
  have mp := lt_of_le_of_lt (Nat.cast_nonneg (α:=ℝ) j) m
  have ab := a.trans b
  have dl := size_pos lp mp
  have db := size_mono lp ab mp
  obtain ⟨t,tl,tu,d⟩ := weights (size_mono lp a mp) (size_mono kp b mp)
  have le := capacity_bound mp lp ab kp tl tu d
  have low : atWeight t L U ≤ Moment.estimate K P := by
    refine (weighted tl tu c.first c.last).trans ?_
    rw [loss_eq lp mp,loss_eq up mp,loss_eq kp mp,d]
    exact concave_loss mp tl tu dl db
  have sc : s*size K P = atWeight t (s*size A P) (s*size B P) := by
    rw [d]
    unfold atWeight
    ring
  refine ⟨sc.le.trans ((weighted tl tu c.floor c.ceiling).trans low),?_⟩
  have high : K-Moment.estimate K P ≤ atWeight t (A-L) (B-U) := by
    exact (sub_le_sub le low).trans_eq (by unfold atWeight;ring)
  have hk := (unit_mono r q m kp.le (le_refl K)).1
  have ord := (unit_mono r q m lp.le ab).2
  have u := unit_chord r q m lp.le ab kp.le tl tu le
  have ne := weighted_pos tl tu c.nonneg (c.nonneg.trans c.order)
  have product := ((mul_le_mul_of_nonneg_left high hk).trans
    (mul_le_mul_of_nonneg_right u ne)).trans (ordered_product tl tu ord c.order)
  have price := weighted tl tu c.left c.right
  refine le_trans ?_ (price.trans low)
  unfold expense
  rw [sc]
  unfold atWeight at product ⊢
  linarith only [product]

theorem Span.later (c : Span R μ P F s A B L U j)
    (r : 0 < R) (q : 0 ≤ μ) (m : (j:ℝ) < P) (a : A ≤ K) (b : K ≤ B)
    (k : 5 ≤ K) (h : 18 ≤ P) {M : ℝ} (pm : P ≤ M) (sp : 0 ≤ s) :
    F + unitPrice R μ P K j * (K-Moment.estimate K M) ≤
      Moment.estimate K M - size K M * s := by
  obtain ⟨safe,paid⟩ := c.interpolate r q m a b
  have kp := c.positive.trans_le a
  have pp := lt_of_le_of_lt (Nat.cast_nonneg (α:=ℝ) j) m
  have mp := pp.trans_le pm
  have d := size_pos kp pp
  have z : size K P ≤ size K M := by
    have eq (x : ℝ) : size K x = size x K := by unfold size; rw [mul_comm K x,add_comm K x]
    rw [eq P,eq M]
    exact size_mono pp pm kp
  have f := Support.target_corner k (le_refl K) h pm
  have pos : s ≤ Moment.target (size K P/P) (size K P/K) := by
    apply le_of_mul_le_mul_left _ d
    rw [mul_comm _ s]
    exact safe
  have v := mul_le_mul z (sub_le_sub f (le_refl s)) (sub_nonneg.mpr pos)
    (size_pos kp mp).le
  rw [mul_sub,mul_sub] at v
  change Moment.estimate K P-size K P*s ≤ Moment.estimate K M-size K M*s at v
  have w : Moment.estimate K P ≤ Moment.estimate K M := by
    linarith only [v,mul_le_mul_of_nonneg_right z sp]
  have nn := (unit_mono r q m kp.le (le_refl K)).1
  have u := mul_le_mul_of_nonneg_left (sub_le_sub (le_refl K) w) nn
  unfold expense at paid
  linarith only [paid,u,v]

#print axioms Span.interpolate
#print axioms Span.later
end
end Prophet58.Capacity
