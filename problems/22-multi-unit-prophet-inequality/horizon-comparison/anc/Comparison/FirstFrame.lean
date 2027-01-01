import Comparison.FromClock

/-! At one remaining pass any first profile is allowed, provided its
rate at that time is at most M times its value. The same local test
then supplies the entire boundary step. -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 6500

variable {k m : ℕ} {W H fee : ℝ → ℝ} {B t : ℝ}

theorem Frame.begin_step (a : Frame m fee B t W H)
    (time : ((m:ℝ)+2)*t = 1)
    (cap : ∀ z ∈ Icc (0:ℝ) 1, H z ≤ ((m:ℝ)+2)*W z)
    {p x y z d : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (l : 0 ≤ x) (h : x ≤ y) (r : y < z) (u : z ≤ 1)
    (g : y < mix p x z) (hd : d ∈ Icc (0:ℝ) 1)
    (e : p*(y-x)=d*((1-p)*(z-y))) :
    localCost m 0 p x y z d + mix p (W x) 0 ≤ W y + fee p := by
  let M := (m:ℝ)+2
  have mp : 0 < M := by unfold M;positivity
  have f := a.test p hp x y z l h r u g d hd e
  unfold row at f
  change p*W x+(1-p)*W z+offset m p x y z d ≤
    W y+(1-p)/M*H z+((mix p x z-y)*M)*t+fee p at f
  have q := mul_le_mul_of_nonneg_left (cap z ⟨l.trans (h.trans r.le),u⟩)
    (div_nonneg (sub_nonneg.mpr hp.2.le) mp.le)
  change (1-p)/M*H z ≤ (1-p)/M*(M*W z) at q
  rw [← mul_assoc,div_mul_cancel₀ _ mp.ne'] at q
  rw [shift,Nat.cast_zero]
  unfold mix
  unfold mix at f g
  change M*t=1 at time
  rw [mul_assoc _ M t,time,mul_one] at f
  simp only [zero_add,one_mul,mul_zero,add_zero]
  linarith only [f,q]

theorem pay_move {A B C E F L M X Y Z p : ℝ}
    (total : p*X+(1-p)*Z+E ≤ Y+F+A*M*B+C)
    (due : F ≤ (1-p)*(Z-L)) {v : ℝ}
    (time : A*(M*B) ≤ A*v) :
    E-v*A+(p*X+(1-p)*L) ≤ Y+C := by
  linarith only [total,due,time]

theorem cover.with_front (q : cover m fee B t W)
    (time : ((m:ℝ)+2)*t = 1)
    (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p)
    (a : Frame m fee B t W H)
    (cap : ∀ z ∈ Icc (0:ℝ) 1, H z ≤ ((m:ℝ)+2)*W z) :
    ∃ U, Rising m fee U ∧ ∀ x ∈ Icc (0:ℝ) 1, U (m+2) x ≤ B := by
  obtain ⟨n,T,V,F,hT,hV,h₀,hf,ht,hs⟩ := q
  let c : Clock := ⟨m+2,by positivity,fun i => T i-T (i+1),
    fun i => sub_nonneg.mpr (ht i)⟩
  have origin : c.M*T n=1 := by rw [hT];exact time
  have advance (b : ℕ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      steps c F n (b+1) z ≤ c.M*(steps c V n (b+1) z-steps c V n b z) :=
    c.advance (g:=fun i => F i z) (f:=fun i => V i z) (h₀ _ hz) (fun i => hs i z hz) b n
  refine ⟨actual c V n,?_,?_⟩
  · refine ⟨?_,le_rfl,free,?_,?_,?_⟩
    · intro b
      cases b with
      | zero => exact le_rfl
      | succ b =>
        have h := c.mono b (fun i => (hf i).base) n
        rw [Clock.const] at h
        exact h
    · intro b _ z hz
      cases b with
      | zero =>
        change 0 ≤ V n z
        rw [hV]
        exact nonneg_of_mul_nonneg_right ((a.pos z hz).trans (cap z hz)) (by positivity)
      | succ b =>
        have h := c.mono (b+1) (fun i => (hf i).pos z hz) n
        rw [Clock.const] at h
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
          ((show 0 ≤ steps c F n (b+1) z from h).trans (advance b z hz)) c.pos)
    · intro b _ p hp x hx z hz
      have r := c.mono b (fun i => (hf i).shape p hp x hx z hz) n
      simp only [actual,steps,mix,Clock.plus,Clock.scale] at r ⊢
      exact r
    intro b _ p hp x y z l xy yz u f
    obtain ⟨d,hd,eq⟩ := split_witness hp xy f
    refine ⟨d,hd,?_⟩
    cases b with
    | zero =>
      change localCost m 0 p x y z d + mix p (V n x) 0 ≤ V n y + fee p
      rw [hV]
      exact a.begin_step time cap hp l xy yz u f hd eq
    | succ b =>
      have delay : c.M*c.avg (b+1) T n ≤ ((b+1:ℕ):ℝ)+1 := by
        linarith only [origin,c.time T (fun i => le_refl _) (b+1) n]
      have increase := mul_le_mul_of_nonneg_left delay (sub_nonneg.mpr f.le)
      have due := mul_le_mul_of_nonneg_left (advance b z ⟨l.trans (xy.trans yz.le),u⟩)
        (div_nonneg (sub_nonneg.mpr hp.2.le) c.pos.le)
      rw [← mul_assoc,div_mul_cancel₀ _ c.pos.ne'] at due
      have tests : ∀ i, row c m p x y z d (fee p) (T i) (V i) (F i) :=
        fun i => (hf i).test p hp x y z l xy yz u f d hd eq
      have total := combine (n:=n) (b+1) tests
      rw [shift,actual,actual]
      change _ + (p*_+(1-p)*_) ≤ _
      exact pay_move total due increase
  intro x hx
  have v := c.mono (m+1) (fun i => (hf i).bound x hx) n
  rw [Clock.const] at v
  exact v

#print axioms cover.with_front
end
end Prophet58.Encounter.Wait
