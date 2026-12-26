import Prophet58.DilationClock
import Prophet58.ChannelEnvelope

/-! Space and time coordinates for the new comparison. The number
of rejections is still the one in the original experiment. -/
namespace Prophet58.Dilation
noncomputable section
open Real Set Channel
set_option maxHeartbeats 1450000

structure Shift (m : Meta) (k : ℕ) (M u v : ℝ) : Prop where
  time : u ∈ Ico (0:ℝ) 1
  space : v ∈ Ioc (0:ℝ) 1
  jump : v ≤ psi u
  room : ∃ s : ℝ, 0 ≤ s ∧
    center m ≤ mesh k * ((m.zone.R:ℝ)*v) * s ∧ (s+1)/M ≤ u+allowance m.cap

def point (m : Meta) (k : ℕ) (v b y : ℝ) :=
  center m + mesh k*((m.zone.R:ℝ)*v)*(y-b)

def span (u M : ℝ) := M/(1-u)

variable {m : Meta} {k n b : ℕ} {M u v y : ℝ}

theorem Shift.length (a : Shift m k M u v) (p : 0 < M) : M ≤ span u M := by
  rw [span,le_div_iff₀ (sub_pos.mpr a.time.2)]
  linarith only [mul_nonneg p.le a.time.1]

theorem Shift.ratio (a : Shift m k M u v) (p : 0 < M) (x : ℝ) :
    x / span u M = (1-u)*(x/M) := by
  have h := sub_pos.mpr a.time.2
  unfold span
  field_simp
  exact mul_comm _ _

theorem locations (m : Meta) (k : ℕ) (v b y z p : ℝ) :
    point m k v (b+1) y = point m k v b z - stride m k (v*(1+z-y)) ∧
    point m k v (b+1) (req p y z) =
      point m k v b z - p*stride m k (v*(1+z-y)) := by
  rw [req_right]
  unfold point stride
  constructor <;> ring

theorem Shift.step (a : Shift m k (n+2:ℝ) u v) (h : Good m) (hk : 0 < k)
    (hy : 0 ≤ y) (hb : y ≤ (n:ℝ)+2) (hx : 0 < point m k v b (feedback n y)) :
    Slow m.cap (((b:ℝ)+1)/span u (n+2:ℝ)) (v*(1+feedback n y-y)) := by
  obtain ⟨s,t,e,z⟩ := a.room
  rw [a.ratio (by positivity)]
  apply scaled_step ⟨a.time.1,a.time.2.le⟩ a.jump hy hb _ z t
  have pr : 0 < (m.zone.R:ℝ) := Nat.cast_pos.mpr h.res
  apply le_of_mul_le_mul_left _ (mul_pos (mesh_pos hk) (mul_pos pr a.space.1))
  unfold point at hx
  linarith only [hx,e]

theorem Shift.jump_bounds (a : Shift m k M u v) (hy : 0 ≤ y) (hb : y ≤ (n:ℝ)+2) :
    v*(1+feedback n y-y) ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg a.space.1.le (Pair.jump hy hb),
    mul_le_one₀ a.space.2 (Pair.jump hy hb) (jump_le hy hb)⟩

end
end Prophet58.Dilation
