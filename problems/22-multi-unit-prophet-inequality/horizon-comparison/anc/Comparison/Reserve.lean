import Comparison.HalfTime

/-! A constant rate on one interval gives a total additional cost
equal to its length times that rate. The slope near a shared endpoint
may be different on the two intervals. -/
namespace Prophet58.Encounter.Wait
open Set
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6700

variable {m : ℕ} {B D t r a h : ℝ} {U V W H F G fee : ℝ → ℝ}

theorem Frame.floor (u : Frame m fee B r U F) {y : ℝ} (e : y ∈ Icc (0:ℝ) 1) :
    -|U 1| ≤ U y := by
  rcases e.1.eq_or_lt with l|l
  · rw [← l]
    exact (neg_nonpos.mpr (abs_nonneg _)).trans u.base
  rcases e.2.eq_or_lt with b|b
  · rw [b];exact neg_abs_le _
  have s := u.shape y ⟨l,b⟩ 1 ⟨zero_le_one,le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩
  rw [show mix y 1 0=y by unfold mix;ring] at s
  unfold mix at s
  have z := mul_le_mul_of_nonneg_left (neg_abs_le (U 1)) l.le
  linarith only [s,z,mul_nonneg (sub_nonneg.mpr b.le) (abs_nonneg (U 1)),
    mul_nonneg (sub_nonneg.mpr b.le) u.base]

theorem reachable.shift (a₀ : 0 ≤ a) (hb : B+a ≤ D)
    (s : reachable m fee B t W) : reachable m fee D t (fun y => W y+a) := by
  intro ε hp
  exact (s ε hp).translate a₀ (by linarith only [hb])

theorem curve (x : Frame m fee B r U F)
    (y : Frame m fee B ((r+t)/2) V (half F G))
    (z : Frame m fee B t W G) (rt : r ≤ t)
    (left : ∀ p ∈ Icc (0:ℝ) 1, (t-r)*F p ≤ 2*(V p-U p))
    (right : ∀ p ∈ Icc (0:ℝ) 1, (t-r)*G p ≤ 2*(W p-V p))
    (tail : reachable m fee B t W) : reachable m fee B r U := by
  have p := x.base.trans (x.bound 0 ⟨le_rfl,zero_le_one⟩)
  have g : Arc m fee B (2*B+|U 1|+|W 1|) r t U V W F G := by
    refine ⟨by positivity,rt,x,y,z,left,right,?_⟩
    intro i hi
    linarith only [x.floor hi,z.floor hi,y.bound i hi]
  exact g.pass tail

theorem reserve (x : Frame m fee B r U F)
    (y : Frame m fee B ((r+t)/2) V (half F G))
    (z : Frame m fee B t W G) (rt : r ≤ t) (ap : 0 ≤ a)
    (left : ∀ p ∈ Icc (0:ℝ) 1, (t-r)*F p ≤ 2*(V p-U p+a))
    (right : ∀ p ∈ Icc (0:ℝ) 1, (t-r)*G p ≤ 2*(W p-V p+a))
    (bd : B ≤ D) (tail : reachable m fee D t W) :
    reachable m fee (D+2*a) r U := by
  have g : 0 ≤ 2*a := by positivity
  apply curve (x.enlarge (bd.trans (le_add_of_nonneg_right g)))
    (y.raise ap (by linarith only [bd,ap])) (z.raise g (by linarith only [bd])) rt
    _ _ (tail.shift g le_rfl)
  · intro i hi
    dsimp only
    linarith only [left i hi]
  intro i hi
  dsimp only
  linarith only [right i hi]

#print axioms reserve
end
end Prophet58.Encounter.Wait
