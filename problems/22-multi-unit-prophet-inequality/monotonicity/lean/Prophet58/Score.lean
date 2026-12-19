import Prophet58.Threshold

/-! A quadratic estimate for a shifted Bellman recursion. The extra real
coordinate is the running score. The estimate holds for every control,
including endpoint cutoffs. No regularity of a maximizing cutoff is used. -/
namespace Prophet58.Score
noncomputable section
open Threshold Set
set_option maxHeartbeats 2000000

def gain (f : ℝ → ℝ) (n j : ℕ) := dp f (n+1) j - dp f n j
def price (f : ℝ → ℝ) (n j : ℕ) := dp f n (j+1) - dp f n j

structure Good (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : 0 < f 1
  top : ∀ p ∈ unit, f p ≤ f 1

variable {f : ℝ → ℝ} {s N y z p L : ℝ} {n j : ℕ}

theorem endpt : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩

theorem Good.bounds (h : Good f) (i b : ℕ) : gain f i b ∈ Icc (0:ℝ) (f 1) := by
  refine ⟨sub_nonneg.mpr (time_mono h.cont endpt h.pos _ _),?_⟩
  cases b with
  | zero => simpa [gain,slot_zero] using h.pos.le
  | succ j =>
    obtain ⟨q,hq,e,_⟩ := attains h.cont (dp f i j) (dp f i (j+1))
    rw [gain,dp,e,reward]
    unfold mix
    linarith only [h.top q hq,mul_nonneg hq.1 (sub_nonneg.mpr
      (slot_mono h.cont endpt h.pos i j))]

theorem band (h : Good f) (b : price f n (j+1) ≤ price f n j) :
    price f n (j+1) ≤ price f (n+1) (j+1) ∧ price f (n+1) (j+1) ≤ price f n j := by
  have l (t : ℕ) := attains h.cont (dp f n t) (dp f n (t+1))
  constructor
  · obtain ⟨q,hq,e,_⟩ := l j
    have d : dp f (n+1) (j+1) = f q + mix q (dp f n j) (dp f n (j+1)) := by
      rw [dp,e,reward]
    have c := lower h.cont n (j+1) hq
    have u := mul_nonneg hq.1 (sub_nonneg.mpr b)
    unfold price at u ⊢
    unfold mix at d c
    linarith only [d,c,u]
  · obtain ⟨q,hq,e,_⟩ := l (j+1)
    have d : dp f (n+1) (j+1+1) = f q + mix q (dp f n (j+1)) (dp f n (j+1+1)) := by
      rw [dp,e,reward]
    have c := lower h.cont n j hq
    have u := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr b)
    unfold price at u ⊢
    unfold mix at d c
    linarith only [d,c,u]

theorem Good.rising (h : Good f) (n : ℕ) :
    ∀ j, price f n j ≤ price f (n+1) j := by
  suffices hi : (∀ j, price f n (j+1) ≤ price f n j) from by
    rintro (_|j)
    · simp only [price,slot_zero,sub_zero]
      exact time_mono h.cont endpt h.pos _ _
    · exact (band h (hi j)).1
  induction n with
  | zero => intro j; simp [price,time_zero]
  | succ i ih =>
    intro j
    refine (band h (ih j)).2.trans ?_
    cases j with
    | zero =>
      simp only [price,slot_zero,sub_zero]
      exact time_mono h.cont endpt h.pos _ _
    | succ j => exact (band h (ih j)).1

theorem Good.falling (h : Good f) (n j : ℕ) :
    gain f (n+1) (j+1) ≤ gain f n (j+1) := by
  obtain ⟨q,hq,e,_⟩ := attains h.cont (dp f (n+1) j) (dp f (n+1) (j+1))
  have d : dp f (n+1+1) (j+1) =
      f q + mix q (dp f (n+1) j) (dp f (n+1) (j+1)) := by rw [dp,e,reward]
  have c := lower h.cont n j hq
  have u := mul_nonneg hq.1 (sub_nonneg.mpr (h.rising n j))
  unfold price at u
  unfold gain
  unfold mix at c d
  linarith only [c,d,u]

def charge (L x : ℝ) := x / max 1 (4*L*(1-x))
def quad (L y z : ℝ) := y*(z+L)^2/(4*L)
def scale (s N : ℝ) := s+N*(1-s)
def trial (f : ℝ → ℝ) (s N L x : ℝ) :=
  f (s*x) + N*(1-s)*f x - (1-s)*f 1*charge L x
def cost (L y n z H : ℝ) := (n-z)*H + quad L y z

theorem charge_cont (L : ℝ) : Continuous (charge L) := by
  apply Continuous.div continuous_id
  · fun_prop
  · intro x; exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem continuous_trial (h : Good f) (s N L : ℝ) : Continuous (trial f s N L) :=
  ((h.cont.comp (continuous_const.mul continuous_id)).add
    (continuous_const.mul h.cont)).sub (continuous_const.mul (charge_cont L))

theorem charge_nn (hp : p ∈ unit) (L : ℝ) : 0 ≤ charge L p :=
  div_nonneg hp.1 (zero_le_one.trans (le_max_left _ _))

theorem quad_nn (hy : 0 ≤ y) (hL : 0 < L) (z : ℝ) : 0 ≤ quad L y z :=
  div_nonneg (mul_nonneg hy (sq_nonneg _)) (by positivity)

theorem quad_up (hy : 0 ≤ y) (hL : 0 < L) (z : ℝ) : z*y ≤ quad L y z := by
  rw [quad,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hy (sq_nonneg (z-L))]

theorem high {H n : ℝ} (hL : 0 < L) (hy : 0 ≤ y) (hh : H ≤ y) (hz : n ≤ z) :
    n*y ≤ cost L y n z H := by
  unfold cost
  linarith only [quad_up hy hL z,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hh)]

theorem empty {H n z : ℝ} (hL : 0 < L) (hy : 0 ≤ y) (hh : H ∈ Icc (0:ℝ) y)
    (hn : 0 ≤ n) : 0 ≤ cost L y n z H := by
  rcases le_total z n with u|u
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr u) hh.1) (quad_nn hy hL z)
  · exact (mul_nonneg hn hy).trans (high hL hy hh.2 u)

/-- Conditional inequality at a single binary decision. The score can
always fall by at most one. -/
theorem transition {X Y : ℝ} (hp : p ∈ unit) (hL : 0 < L)
    (hx : 0 ≤ X) (hy : Y ≤ y) (z : ℝ) (t : ℝ) :
    ∃ a b, z-1 ≤ a ∧ z-1 ≤ b ∧
      Y-y*charge L p + mix p (cost L y t a X) (cost L y t b Y) ≤
        cost L y (t+1) z (mix p X Y) := by
  rcases le_total (4*L*(1-p)) 1 with h|h
  · refine ⟨z,z,by linarith,by linarith,?_⟩
    rw [charge,max_eq_left h,div_one]
    unfold cost mix
    linarith only [mul_nonneg hp.1 (add_nonneg hx (sub_nonneg.mpr hy))]
  · have l : 0 < 1-p := pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
    have t0 : z-1 ≤ z+p/(1-p) := by
      linarith only [div_nonneg hp.1 l.le]
    refine ⟨z-1,z+p/(1-p),le_rfl,t0,?_⟩
    rw [charge,max_eq_right h]
    apply le_of_eq
    unfold cost quad mix
    field_simp
    ring

theorem immediate (h : Good f) (hp : p ∈ unit) (hs : s ∈ unit)
    (i j : ℕ) (N L : ℝ) :
    trial f s N L p + scale s N * mix p (dp f i j) (dp f i (j+1))
    ≤ scale s N * dp f (i+1) (j+1) +
       (1-s)*(gain f i (j+1) - f 1*charge L p -
       N * (dp f (i+1) (j+1) - f p - mix p (dp f i j) (dp f i (j+1)))) := by
  have u := lower h.cont i j (show s*p ∈ unit from
    ⟨mul_nonneg hs.1 hp.1,(mul_le_of_le_one_right hs.1 hp.2).trans hs.2⟩)
  unfold mix at u
  unfold trial scale gain mix
  linarith only [u]

theorem slack (h : Good f) (hp : p ∈ unit) (i j : ℕ) :
    0 ≤ dp f (i+1) (j+1)-f p-mix p (dp f i j) (dp f i (j+1)) ∧
    mix p (gain f i j) (gain f i (j+1)) ≤ gain f (i+1) (j+1) +
      (dp f (i+1) (j+1)-f p-mix p (dp f i j) (dp f i (j+1))) := by
  have x := lower h.cont i j hp
  have y := lower h.cont (i+1) j hp
  unfold gain mix
  unfold mix at x y
  constructor <;> linarith only [x,y]

theorem stop (h : Good f) (hs : s ∈ unit) (hn : 0 ≤ N) (L : ℝ) (n j : ℕ) :
    dp (trial f s N L) n j ≤
      scale s N * dp f n j + (1-s)*(n:ℝ)*f 1 := by
  have hδ := sub_nonneg.mpr hs.2
  induction n generalizing j with
  | zero => simp [time_zero]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [slot_zero,mul_zero,zero_add]
      exact mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) h.pos.le
    | succ j =>
      obtain ⟨p,hp,e,_⟩ := attains (continuous_trial h s N L)
        (dp (trial f s N L) n j) (dp (trial f s N L) n (j+1))
      have u := immediate h hp hs n j N L
      have v := mix_mono hp.1 hp.2 (ih j) (ih (j+1))
      have w := mul_le_mul_of_nonneg_left (show
          gain f n (j+1) - f 1*charge L p -
            N*(dp f (n+1) (j+1) - f p - mix p (dp f n j) (dp f n (j+1))) ≤ f 1 by
          linarith only [(h.bounds n (j+1)).2, mul_nonneg h.pos.le (charge_nn hp L),
            mul_nonneg hn (slack h hp n j).1]) hδ
      rw [dp,e,reward,Nat.cast_succ]
      unfold mix at u v w ⊢
      linarith only [u,v,w]

theorem shift (h : Good f) (hs : s ∈ unit) (hL : 0 < L) (hn : 0 ≤ N)
    (n j : ℕ) {z : ℝ} (hz : (n:ℝ)-N ≤ z) :
    dp (trial f s N L) n j ≤ scale s N * dp f n j +
       (1-s)*cost L (f 1) n z (gain f n j) := by
  have hδ := sub_nonneg.mpr hs.2
  have start (i j : ℕ) (z : ℝ) :=
    mul_nonneg hδ (empty (z:=z) hL h.pos.le (h.bounds i j) (Nat.cast_nonneg i))
  induction n generalizing j z with
  | zero =>
    rw [time_zero,time_zero,mul_zero,zero_add]
    exact start _ _ _
  | succ n ih =>
    cases j with
    | zero =>
      rw [slot_zero,slot_zero,mul_zero,zero_add]
      exact start _ _ _
    | succ j =>
      by_cases hu : (↑(n+1:ℕ):ℝ) ≤ z
      · apply (stop h hs hn L _ _).trans
        rw [mul_assoc (1-s)]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (high hL h.pos.le (h.bounds _ _).2 hu) hδ)
      have ht : 0 ≤ ((n:ℝ)+1-z) := by
        rw [Nat.cast_succ] at hu
        exact sub_nonneg.mpr (not_le.mp hu).le
      rw [Nat.cast_succ] at hz ⊢
      obtain ⟨p,hp,e,_⟩ := attains (continuous_trial h s N L)
        (dp (trial f s N L) n j) (dp (trial f s N L) n (j+1))
      obtain ⟨a,b,ha,hb,c⟩ := transition hp hL (h.bounds n j).1 (h.bounds n (j+1)).2 z n
      have left := ih j (z:=a) (by linarith only [ha,hz])
      have right := ih (j+1) (z:=b) (by linarith only [hb,hz])
      have v := mix_mono hp.1 hp.2 left right
      have u := immediate h hp hs n j N L
      have lift : cost L (f 1) ((n:ℝ)+1) z (mix p (gain f n j) (gain f n (j+1))) ≤
          cost L (f 1) ((n:ℝ)+1) z (gain f (n+1) (j+1)) +
          N*(dp f (n+1) (j+1) - f p - mix p (dp f n j) (dp f n (j+1))) := by
        have t := slack h hp n j
        unfold cost
        linarith only [mul_le_mul_of_nonneg_left t.2 ht,
          mul_nonneg (show 0 ≤ N-((n:ℝ)+1-z) by linarith only [hz]) t.1]
      have w := mul_le_mul_of_nonneg_left (c.trans lift) hδ
      rw [dp,e,reward]
      unfold mix at u v w ⊢
      linarith only [u,v,w]

theorem root (h : Good f) (hs : s ∈ unit) (hL : 0 < L) (n j : ℕ) {N : ℝ}
    (e : N = (n:ℝ)+1) :
    dp (trial f s N L) (n+1) (j+1) ≤
      scale s N * dp f (n+1) (j+1) +
      (1-s)*(N*gain f n (j+1)+f 1*L/4) := by
  have hN : 0 ≤ N := by rw [e]; positivity
  refine (shift h hs hL hN (n+1) (j+1) (z:=0)
    (by rw [Nat.cast_succ,e];linarith)).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
  rw [cost,Nat.cast_succ,← e,sub_zero,
      show quad L (f 1) 0 = f 1*L/4 by unfold quad;field_simp;ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.falling n j) hN) le_rfl

end
end Prophet58.Score
