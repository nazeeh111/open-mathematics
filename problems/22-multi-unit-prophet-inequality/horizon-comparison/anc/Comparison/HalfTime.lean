import Comparison.Traverse

/-! Quadratic interpolation in time. The two half intervals each
have one quarter of the upper bound for the error of a single forward
step. Subdivision can be proved once without choosing a mesh. -/
namespace Prophet58.Encounter.Wait
open Set
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6200

def half (U V : ℝ → ℝ) := blend (1/2) U V
def center (U V W : ℝ → ℝ) := half (half U V) (half V W)
variable {m : ℕ} {A B r t D : ℝ} {fee U V W F G : ℝ → ℝ}

theorem Frame.middle (l : Frame m fee B r U F) (h : Frame m fee B t V G) :
    Frame m fee B ((r+t)/2) (half U V) (half F G) := by
  rw [show (r+t)/2 = mix (1/2) r t by unfold mix;ring]
  exact l.mix_time h (by norm_num) (by norm_num)

structure Arc (m : ℕ) (fee : ℝ → ℝ) (B A r t : ℝ) (U V W F G : ℝ → ℝ) : Prop where
  low : 0 ≤ A
  order : r ≤ t
  first : Frame m fee B r U F
  mid : Frame m fee B ((r+t)/2) V (half F G)
  last : Frame m fee B t W G
  start : ∀ y ∈ Icc (0:ℝ) 1, (t-r)*F y ≤ 2*(V y-U y)
  stop : ∀ y ∈ Icc (0:ℝ) 1, (t-r)*G y ≤ 2*(W y-V y)
  error : ∀ y ∈ Icc (0:ℝ) 1, 2*V y-U y-W y ≤ A

theorem Arc.middle (a : Arc m fee B A r t U V W F G) :
    Frame m fee B ((r+t)/2) (center U V W) (half F G) := by
  have l := a.first.middle a.mid
  have h := a.mid.middle a.last
  have v := l.middle h
  rw [show ((r+(r+t)/2)/2+((r+t)/2+t)/2)/2=(r+t)/2 by ring,
      show half (half F (half F G)) (half (half F G) G) = half F G by
        funext x;unfold half blend mix;ring] at v
  exact v

theorem Arc.left (a : Arc m fee B A r t U V W F G) :
    Arc m fee B (A/4) r ((r+t)/2) U (half U V) (center U V W) F (half F G) := by
  refine ⟨div_nonneg a.low (by norm_num),by linarith only [a.order],a.first,
    a.first.middle a.mid,a.middle,?_,?_,?_⟩
  · intro y hy
    unfold half blend mix
    linarith only [a.start y hy]
  · intro y hy
    unfold center half blend mix
    linarith only [a.start y hy,a.stop y hy]
  intro y hy
  unfold center half blend mix
  linarith only [a.error y hy]

theorem Arc.right (a : Arc m fee B A r t U V W F G) :
    Arc m fee B (A/4) ((r+t)/2) t (center U V W) (half V W) W (half F G) G := by
  refine ⟨div_nonneg a.low (by norm_num),by linarith only [a.order],a.middle,
    a.mid.middle a.last,a.last,?_,?_,?_⟩
  · intro y hy
    unfold center half blend mix
    linarith only [a.start y hy,a.stop y hy]
  · intro y hy
    unfold half blend mix
    linarith only [a.stop y hy]
  intro y hy
  unfold center half blend mix
  linarith only [a.error y hy]

theorem Frame.enlarge (f : Frame m fee B r U F) (l : B ≤ D) :
    Frame m fee D r U F :=
  ⟨f.base,fun _ h => (f.bound _ h).trans l,f.pos,f.shape,f.test⟩

theorem Arc.walk (n : ℕ) (a : Arc m fee B A r t U V W F G)
    (tail : cover m fee D t W) (size : B ≤ D) :
    cover m fee (D+A/2^n) r U := by
  induction n generalizing A r t U V W F G D with
  | zero =>
    rw [pow_zero,div_one]
    apply (tail.translate a.low le_rfl).prepend
      (a.first.enlarge (size.trans (le_add_of_nonneg_right a.low))) a.order
    intro y hy
    linarith only [a.start y hy,a.error y hy]
  | succ n ih =>
    have e := ih a.right tail size
    have s : B ≤ D+A/4/2^n := size.trans
      (le_add_of_nonneg_right (div_nonneg (div_nonneg a.low (by norm_num)) (by positivity)))
    have z := ih a.left e s
    rw [show D+A/4/2^n+A/4/2^n = D+A/2^(n+1) by rw [pow_succ];ring] at z
    exact z

def reachable (m : ℕ) (fee : ℝ → ℝ) (B r : ℝ) (U : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → cover m fee (B+ε) r U

theorem cover.raise (e : cover m fee B r U) (l : B ≤ D) : cover m fee D r U := by
  simpa only [add_zero] using e.translate (a:=0) le_rfl (by simpa using l : B+0 ≤ D)

theorem cover.approx (e : cover m fee B r U) : reachable m fee B r U :=
  fun _ h => e.raise (le_add_of_nonneg_right h.le)

theorem Arc.pass (a : Arc m fee B A r t U V W F G) (tail : reachable m fee B t W) :
    reachable m fee B r U := by
  intro ε e
  have h : 0 < ε/2 := half_pos e
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (A/(ε/2)) (show (1:ℝ) < 2 by norm_num)
  have g : A/2^n < ε/2 := (div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm];exact (div_lt_iff₀ h).mp hn)
  exact (a.walk n (tail _ h) (le_add_of_nonneg_right h.le)).raise (by linarith only [g])

#print axioms Arc.pass
end
end Prophet58.Encounter.Wait
