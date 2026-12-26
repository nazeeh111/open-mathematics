import Prophet58.DilationShift
import Prophet58.DilationRise

/-! The Bellman comparison at the new space and time scales. -/
namespace Prophet58.Dilation
noncomputable section
open Channel Set
set_option maxHeartbeats 1700000

def value (m : Meta) (k : ℕ) (M u v : ℝ) (F : ℝ → Face) (b : ℕ) (y : ℝ) :=
  if (b:ℝ) ≤ M then
    amount (F ((b:ℝ)/span u M)) (span u M) (point m k v b y)/(factor m k*v)
  else 0

def debit (m : Meta) (k : ℕ) (M u v p : ℝ) :=
  Channel.charge m k (span u M)*pay m.j p/(factor m k*v)

variable {m : Meta} {k b n : ℕ} {F : ℝ → Face} {M p y cap u v : ℝ}

theorem on_path (w : Walk m k F) (h : Good m) (hk : 0 < k)
    (mp : 0 < M) (a : Shift m k M u v) (b : ℕ) (y : ℝ) :
    0 ≤ value m k M u v F b y := by
  have mh := mp.trans_le (a.length mp)
  unfold value
  split
  next hb =>
    have r := (w.law ((b:ℝ)/span u M)
      ⟨div_nonneg (Nat.cast_nonneg _) mh.le,(div_le_one mh).mpr
        (hb.trans (a.length mp))⟩).2
    exact div_nonneg (add_nonneg (r.2.2.1 _).1
      (div_nonneg r.1 mh.le)) (mul_pos (factor_pos h hk) a.space.1).le
  exact le_rfl

theorem terminal (w : Walk m k F) (h : Good m) (hk : 0 < k)
    (mp : 0 < M) (a : Shift m k M u v) (y : ℝ) :
    y ≤ value m k M u v F 0 y := by
  have r := (w.law 0 ⟨le_rfl,zero_le_one⟩).2
  have mh := mp.trans_le (a.length mp)
  rw [value,Nat.cast_zero,if_pos mp.le,zero_div,
      le_div_iff₀ (mul_pos (factor_pos h hk) a.space.1)]
  have q := (r.2.2.1 (point m k v 0 y)).2
  refine le_add_of_le_of_nonneg (le_trans (le_of_eq ?_) q) (div_nonneg r.1 mh.le)
  unfold point Channel.center factor Channel.Band.scaleX
  ring

theorem one_step (w : Walk m k F) (h : Good m) (hk : 0 < k)
    (a : Shift m k (n+2:ℝ) u v) (hb : (b:ℝ)+1 ≤ (n:ℝ)+2)
    (hp : 0 < p) (hu : p < 1) (hy : 0 ≤ y) (hv : y ≤ (n:ℝ)+2) :
    mix p (value m k (n+2:ℝ) u v F (b+1) y)
      (value m k (n+2:ℝ) u v F b (feedback n y)) ≤
      value m k (n+2:ℝ) u v F (b+1) (req p y (feedback n y)) +
        debit m k (n+2:ℝ) u v p := by
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have mp : 0 < (n:ℝ)+2 := by positivity
  have mh := mp.trans_le (a.length mp)
  have d := delay mh (hb.trans (a.length mp))
  have r := w.ordered _ d.1 _ d.2.1 d.2.2.1
  obtain ⟨l,_⟩ := w.law _ d.1
  obtain ⟨s,f⟩ := w.law _ d.2.1
  have e := d.2.2.2
  rw [←l,←s] at e
  have q : 0 ≤ span u ((n:ℝ)+2)/k * odds p := by
    have j := sub_pos.mpr hu
    unfold odds
    positivity
  have test := f.2.2.2 (point m k v b (feedback n y)) _ _ q (a.jump_bounds hy hv)
    (by rw [s];exact a.step h hk hy hv)
  have norm := distribute kp mh (mesh_sq hk) hu test
  have upper := comparison f.2.1 r e hu norm
  have hb' : (b:ℝ) ≤ (n:ℝ)+2 := by linarith only [hb]
  obtain ⟨i,j⟩ := locations m k v b y (feedback n y) p
  simp only [value,Nat.cast_succ,if_pos hb,if_pos hb',debit]
  rw [i,j]
  exact comparison_div (mul_pos (factor_pos h hk) a.space.1) upper

theorem envelope (w : Walk m k F) (h : Good m) (hk : 0 < k)
    (a : Shift m k (n+2:ℝ) u v) (c : cap < 1) :
    Envelope (n+2:ℝ) cap (feedback n) (debit m k (n+2:ℝ) u v)
      (value m k (n+2:ℝ) u v F) := by
  have mp : 0 < (n:ℝ)+2 := by positivity
  have mh := mp.trans_le (a.length mp)
  exact ⟨fun b y _ _ => on_path w h hk mp a b y,
    fun y _ _ => terminal w h hk mp a y,
    fun _ l r => div_nonneg (charge_nn m (Nat.cast_pos.mpr hk) mh l (r.trans_lt c))
      (mul_pos (factor_pos h hk) a.space.1).le,
    fun _ _ _ hb hp _ hu hy hv _ _ _ => one_step w h hk a hb hp hu hy hv⟩

end
end Prophet58.Dilation
