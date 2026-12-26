import Prophet58.BoundaryGeomLower

/-! Two-sided bound with the exact exhaustion recursion. The finite
constant-action strategies suffice for the lower side of the supremum. -/
namespace Prophet58.Geom
noncomputable section
open Gate Real Filter Topology
set_option maxHeartbeats 700000

def squared (m : ℕ) (q : ℝ) :=
  q*(1+((m:ℝ)+2)*q)*((5*((m:ℝ)+2)-3)/(((m:ℝ)+2)*((m:ℝ)+3)))/2

def radius (m : ℕ) (q : ℝ) := √(squared m q)

def unlimited (m : ℕ) (q : ℝ) :=
  sSup (Set.range (fun j : ℕ => sSup (attainable (j+1) m q)))

variable {q : ℝ} (hq : 0 ≤ q) (hu : q < 1)
include hq

theorem risk_le (m : ℕ) : risk m q ≤ 4*squared m q := by
  have h := mul_le_mul_of_nonneg_left (squares_bound m)
    (by positivity : 0 ≤ 2*q*(1+((m:ℝ)+2)*q))
  unfold risk squared
  linarith only [h]

private theorem optimize {m : ℕ} {x : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t*x ≤ t^2/16+risk m q) : x ≤ radius m q := by
  rcases le_total x 0 with a|a
  · exact a.trans (sqrt_nonneg _)
  have z := h (8*x) (by positivity)
  have u : x^2 ≤ squared m q := by linarith only [z,risk_le hq m]
  exact (le_sqrt_of_sq_le u)

include hu

theorem bound (j m : ℕ) :
    root m q-radius m q-((m:ℝ)+2)*overrun q j (m+2) ≤ sSup (attainable j m q) ∧
    sSup (attainable j m q) ≤ root m q+radius m q := by
  obtain ⟨z,hz,l⟩ := lower_t hq hu j m
  have ub (w : ℝ) (hw : w ∈ attainable j m q) : w ≤ root m q+radius m q := by
    rw [add_comm,← sub_le_iff_le_add]
    apply optimize hq
    intro t ht
    have e := upper_t hq hu ht
      (show Pay m q j (m+2) ((m:ℝ)+2) w from hw)
    linarith only [e]
  have high : BddAbove (attainable j m q) := ⟨_,fun w => ub w⟩
  refine ⟨le_trans ?_ (le_csSup high hz),csSup_le ⟨z,hz⟩ ub⟩
  have low : root m q-z-((m:ℝ)+2)*overrun q j (m+2) ≤ radius m q := by
    apply optimize hq
    intro t ht
    linarith only [l t ht]
  linarith only [low]

theorem uniform (m : ℕ) :
    |unlimited m q-root m q| ≤ radius m q := by
  let f := fun j : ℕ => sSup (attainable (j+1) m q)
  have u : ∀ z ∈ Set.range f, z ≤ root m q+radius m q := by
    rintro _ ⟨j,rfl⟩
    exact (bound hq hu (j+1) m).2
  have h : BddAbove (Set.range f) := ⟨_,u⟩
  have upper : unlimited m q ≤ root m q+radius m q := csSup_le (Set.range_nonempty f) u
  have lim := ((overrun_limit hq hu (m+2)).comp (tendsto_add_atTop_nat 1)).const_mul
    ((m:ℝ)+2)
  rw [mul_zero] at lim
  have lower : root m q-radius m q ≤ unlimited m q := by
    have a := (tendsto_const_nhds (x := root m q-radius m q)).sub lim
    rw [sub_zero] at a
    refine le_of_tendsto' a (fun j => ?_)
    exact (bound hq hu (j+1) m).1.trans (le_csSup h (Set.mem_range_self j))
  rw [abs_le]
  constructor <;> linarith only [upper,lower]

end
end Prophet58.Geom
