import Comparison.JoinTime

/-! The ledger is kept in real time. Evaluating it at the actual
spaced visits gives the family of whole-number bounds. -/
namespace Prophet58.Support.Delay
open Channel Set Segment
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5400

def instant (a : Angle) (m b : ℕ) := tick a m * b

def charged (a : Angle) (k m h i : ℕ) (F : ℝ → Curve.Level) :=
  ∀ b, b < m+2 → instant a m (b+1) ≤ i → ∀ w : ℝ, 0 ≤ w → w ≤ (m:ℝ)+2 →
    ∃ d, h/(S:ℝ)*(1+feedback m w-w) ≤ d ∧
    Test (k+1) (m+2) (a.low.amount a.band) a.low.deg
      (F (instant a m b)).height (F (instant a m (b+1))).height (loc a h b m w) d

structure Record (a : Angle) (k m h i u v : ℕ) (p : Rate) (F : ℝ → Curve.Level) : Prop where
  initial : F 0 = Products.level a.band u
  last : F i = Products.level a.band v
  old : previous F a i p
  good : goodOn F i
  paid : charged a k m h i F

structure Setting (a : Angle) (m h c : ℕ) : Prop where
  grid : Grid a h
  wait : waitOK a h c = true
  bp : 0 < a.B
  limit : a.B ≤ m+2

variable {a : Angle} {m b i u h c k v : ℕ} {s : Block} {p : Rate}
  {F : ℝ → Curve.Level} {w t : ℝ}

theorem tick_bounds (e : Setting a m h c) :
    tick a m ∈ Ioc (0:ℝ) 1 := by
  have bp := e.bp
  exact ⟨by unfold tick;positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast e.limit)⟩

theorem tick_zero (a : Angle) (m : ℕ) : instant a m 0 = 0 := by simp [instant]
theorem tick_step (a : Angle) (m b : ℕ) :
    instant a m (b+1) = instant a m b + tick a m := by
  unfold instant;rw [Nat.cast_succ,mul_add,mul_one]

theorem begin_record (e : Setting a m h c) (init : a.band.shape u = true)
    (p : Rate) (k : ℕ) :
    Record a k m h 0 u u p (fun _ => Products.level a.band u) := by
  have r := (tick_bounds e).1
  refine ⟨rfl,rfl,?_,fun _ _ => ⟨Track.direction init,fun x => Band.pos_height init x⟩,?_⟩
  · intro d x dl _ dh
    rw [Nat.cast_zero] at dh
    simp [le_antisymm dh dl]
  intro b _ t
  have t0 : 0 < instant a m (b+1) := by unfold instant;positivity
  rw [Nat.cast_zero] at t
  exact (not_le_of_gt t0 t).elim

theorem collect {U V : Curve.Level} {K M μ x d L : ℝ} {j : ℕ}
    (gv : V.Good)
    (pay : ∀ l : ℝ, 0 ≤ l → remCost K V x d l ≤ L + μ*l^(j+1))
    (fee : L ≤ M*(V.height x-U.height x)) :
    Test K M μ j U.height V.height x d := by
  refine ⟨V.height x,V.slope x,gv x,fun l hl => ?_⟩
  have u := pay l hl
  unfold remCost at u
  linarith only [u,fee]

theorem advance (e : Setting a m h c) (r : Record a k m h i u v p F)
    (ok : s.good a k h c i v p = true) :
    Record a k m h (i+s.data.n) u s.data.last s.data.right
      (splice F a s.data v i) := by
  have g := ok
  simp only [Block.good,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨⟨⟨sh,pr⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := g
  have n := (SliceData.unpack pr 0).pos
  refine ⟨(splice_left _ _ _ _ (Nat.cast_nonneg i)).trans r.initial,splice_at r.last n,
    splice_previous r.last pr,splice_good r.last r.good sh n,?_⟩
  intro b hb hu w wl wh
  have t0 := tick_bounds e
  have old : instant a m b ≤ instant a m (b+1) := by
    rw [tick_step];exact le_add_of_nonneg_right t0.1.le
  rcases le_or_gt (instant a m (b+1)) (i:ℝ) with y|y
  · rw [splice_left _ _ _ _ (old.trans y),splice_left _ _ _ _ y]
    exact r.paid b hb y w wl wh
  let z := instant a m (b+1)
  let t := (z-i)/(s.data.n:ℝ)
  have np : 0 < (s.data.n:ℝ) := by linarith only [n]
  have t1 : t ∈ Icc (0:ℝ) 1 := by
    rw [Nat.cast_add] at hu
    exact ⟨div_nonneg (sub_nonneg.mpr y.le) np.le,(div_le_one np).mpr
      (by unfold z; linarith only [hu])⟩
  have ti : z=i+(s.data.n:ℝ)*t := by unfold t;rw [mul_div_cancel₀ _ np.ne'];ring
  have tj : z - tick a m = instant a m b := by unfold z;rw [tick_step,add_sub_cancel_right]
  have tk : tick a m*((b:ℝ)+1)=i+(s.data.n:ℝ)*t := by
    rw [← ti];unfold z instant;rw [Nat.cast_succ]
  have tp : 0 ≤ z - tick a m := by
    rw [tj,instant]
    exact mul_nonneg t0.1.le (Nat.cast_nonneg _)
  have x := splice_price r.last pr r.old t1 t0.1 t0.2 tp ti (loc a h b m w)
  rw [tj] at x
  obtain ⟨d,l,f⟩ := Block.pay ok e.grid e.wait e.bp e.limit t1 tk wl wh
  rw [splice_right _ r.last y.le]
  refine ⟨d,l,collect (SliceData.safe sh t1).1 f ?_⟩
  unfold SliceData.pay
  unfold tick at x
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((m:ℝ)+2)] at x
  exact x

end
end Prophet58.Support.Delay
