import Prophet58.ChannelCost
import Prophet58.ChannelRange

/-! State coordinates before and after an untruncated transition.
The visit need only be located when it is to the right of the
constant part of the spline. -/
namespace Prophet58.Channel
noncomputable section
open Real Set
set_option maxHeartbeats 1100000

def position (m : Meta) (k : ℕ) (b y : ℝ) :=
  ((m.zone.J:ℝ)+1/2) + mesh k*((m.zone.R:ℝ)*(y-b))

def stride (m : Meta) (k : ℕ) (g : ℝ) := mesh k*((m.zone.R:ℝ)*g)

variable {m : Meta} {k n b : ℕ} {y p z : ℝ}

theorem branch_take (m : Meta) (k : ℕ) (b y z : ℝ) :
    position m k (b+1) y = position m k b z - stride m k (1+z-y) := by
  unfold position stride
  ring

theorem branch_mix (m : Meta) (k : ℕ) (b y z p : ℝ) :
    position m k (b+1) (req p y z) =
      position m k b z - p*stride m k (1+z-y) := by
  rw [req_right]
  unfold position stride
  ring

theorem cap_bound (h : Good m) (hk : 0 < k) (hi : k ≤ m.zone.high) :
    1 ≤ mesh k*(m.cap:ℝ) := by
  have e : (k:ℝ) ≤ (m.cap:ℝ)^2 := by exact_mod_cast hi.trans h.cap
  rw [mesh,one_div,le_inv_mul_iff₀ (by positivity : 0 < √(k:ℝ)),mul_one]
  exact (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,e⟩

theorem inside_lower (h : Good m) (hk : 0 < k) (hi : k ≤ m.zone.high)
    (x : 0 < position m k b z) : (b:ℝ)-2*m.cap ≤ z := by
  have r : 0 < (m.zone.R:ℝ) := Nat.cast_pos.mpr h.res
  have p := mul_pos (mesh_pos hk) r
  have a : 2*(m.zone.J:ℝ)+1 ≤ 4*m.zone.R := by exact_mod_cast h.span
  have f := mul_le_mul_of_nonneg_left (cap_bound h hk hi) r.le
  unfold position at x
  apply le_of_mul_le_mul_left _ p
  linarith only [a,f,x]

theorem good_move (h : Good m) (hk : 0 < k) (hi : k ≤ m.zone.high)
    (hm : size ≤ n+2) (hy : 0 ≤ y) (hu : y ≤ (n:ℝ)+2)
    (x : 0 < position m k b (feedback n y)) :
    Slow m.cap (((b:ℝ)+1)/(n+2:ℝ)) (1+feedback n y-y) :=
  slow_step hm hy hu (inside_lower h hk hi x)

theorem delay {M : ℝ} (hm : 0 < M) (hb : (b:ℝ)+1 ≤ M) :
    (b:ℝ)/M ∈ Icc (0:ℝ) 1 ∧ ((b:ℝ)+1)/M ∈ Icc (0:ℝ) 1 ∧
      (b:ℝ)/M ≤ ((b:ℝ)+1)/M ∧ ((b:ℝ)+1)/M-(b:ℝ)/M=1/M :=
  ⟨⟨by positivity,(div_le_one hm).mpr (by linarith only [hb])⟩,
    ⟨by positivity,(div_le_one hm).mpr hb⟩,
    div_le_div_of_nonneg_right (by linarith) hm.le,
    by rw [← sub_div,add_sub_cancel_left]⟩

end
end Prophet58.Channel
