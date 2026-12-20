import Prophet58.ChannelWalk
import Prophet58.ChannelScale

/-! The envelope charges a power of the normalized selection odds.
The correction absorbs the difference between a derivative and a
backward time difference, even if the latter crosses several knots. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1700000

def factor (m : Meta) (k : ℕ) := m.zone.scaleX * mesh k

def value (m : Meta) (k : ℕ) (M : ℝ) (F : ℝ → Face) (b : ℕ) (y : ℝ) :=
  if (b:ℝ) ≤ M then
    amount (F ((b:ℝ)/M)) M (position m k b y)/factor m k
  else 0

def debit (m : Meta) (k : ℕ) (M p : ℝ) :=
  charge m k M * pay m.j p / factor m k

variable {m : Meta} {k b n : ℕ} {F : ℝ → Face} {M p y cap : ℝ}

theorem factor_pos (h : Good m) (hk : 0 < k) : 0 < factor m k :=
  mul_pos h.scale (mesh_pos hk)

theorem Walk.nonnegative (w : Walk m k F) (h : Good m) (hk : 0 < k)
    (hm : 0 < M) (b : ℕ) (y : ℝ) : 0 ≤ value m k M F b y := by
  unfold value
  split
  next hb =>
    have r := (w.law ((b:ℝ)/M)
      ⟨by positivity,(div_le_one hm).mpr hb⟩).2
    exact div_nonneg (add_nonneg (r.2.2.1 _).1
      (div_nonneg r.1 hm.le)) (factor_pos h hk).le
  exact le_rfl

theorem Walk.terminal (w : Walk m k F) (h : Good m) (hk : 0 < k)
    (hm : 0 < M) (y : ℝ) : y ≤ value m k M F 0 y := by
  have a := (w.law 0 ⟨le_rfl,zero_le_one⟩).2
  rw [value,Nat.cast_zero,if_pos hm.le,zero_div,le_div_iff₀ (factor_pos h hk)]
  have v := (a.2.2.1 (position m k 0 y)).2
  refine le_add_of_le_of_nonneg (le_trans (le_of_eq ?_) v) (div_nonneg a.1 hm.le)
  unfold position factor Band.scaleX
  ring

theorem Walk.step (w : Walk m k F) (h : Good m)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high)
    (hm : size ≤ n+2) (hb : (b:ℝ)+1 ≤ (n:ℝ)+2)
    (hp : 0 < p) (hu : p < 1) (hy : 0 ≤ y) (hv : y ≤ (n:ℝ)+2) :
    mix p (value m k (n+2:ℝ) F (b+1) y) (value m k (n+2:ℝ) F b (feedback n y)) ≤
      value m k (n+2:ℝ) F (b+1) (req p y (feedback n y)) + debit m k (n+2:ℝ) p := by
  have hk := (show 0 < 5 by decide).trans_le (h.lo.trans lo)
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have mp : 0 < (n:ℝ)+2 := by positivity
  have d := delay mp hb
  have r := w.ordered _ d.1 _ d.2.1 d.2.2.1
  obtain ⟨a,_⟩ := w.law _ d.1
  obtain ⟨s,l⟩ := w.law _ d.2.1
  have f := d.2.2.2
  rw [←a,←s] at f
  have q : 0 ≤ ((n:ℝ)+2)/k * odds p := by
    have j := sub_pos.mpr hu
    unfold odds
    positivity
  have g : 1+feedback n y-y ∈ Icc (0:ℝ) 1 :=
    ⟨Pair.jump hy hv,jump_le hy hv⟩
  have cond := l.2.2.2 (position m k b (feedback n y)) _ _ q g
    (by rw [s]; exact good_move h hk hi hm hy hv)
  have norm := distribute kp mp (mesh_sq hk) hu cond
  have target := comparison l.2.1 r f hu norm
  have hb' : (b:ℝ) ≤ (n:ℝ)+2 := by linarith only [hb]
  simp only [value,Nat.cast_succ,if_pos hb,if_pos hb',debit]
  rw [branch_take m k b y (feedback n y),branch_mix]
  exact comparison_div (factor_pos h hk) target

theorem Walk.envelope (w : Walk m k F) (h : Good m)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high)
    (hm : size ≤ n+2) (c : cap < 1) :
    Envelope (n+2:ℝ) cap (feedback n) (debit m k (n+2:ℝ)) (value m k (n+2:ℝ) F) := by
  have hk := (show 0 < 5 by decide).trans_le (h.lo.trans lo)
  have mp : 0 < (n:ℝ)+2 := by positivity
  exact ⟨fun b y _ _ => w.nonnegative h hk mp b y,
    fun y _ _ => w.terminal h hk mp y,
    fun _ l r => div_nonneg (charge_nn m (Nat.cast_pos.mpr hk) mp l (r.trans_lt c))
      (factor_pos h hk).le,
    fun _ _ _ hb hp _ hu hy hv _ _ _ => w.step h lo hi hm hb hp hu hy hv⟩

end
end Prophet58.Channel
