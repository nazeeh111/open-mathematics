import Prophet58.TiltLayer
import Prophet58.Supply
import Prophet58.Payoff

/-! The least nonnegative loss per unit of upper-tail probability.
No dominance assumption is needed for this definition or for its bound. -/

namespace Prophet58.Tilt.Profile
noncomputable section
open Set

variable {m : ℕ} (G : Profile m)

def gap (k : ℕ) (q : ℝ) :=
  ((m:ℝ)+2)*Beta.capped q (k+m+2) (k+1) - aggregate k m (G.floorAt q)

def tests (k : ℕ) := insert (0:ℝ) ((fun q => G.gap k q / q) '' Ioc 0 1)

def debit (k : ℕ) := sSup (G.tests k)

def sufficient (k : ℕ) := ∀ q ∈ Icc (0:ℝ) 1, G.gap k q ≤ 0

theorem gap_bound (k : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    G.gap k q ≤ ((m:ℝ)+2)*(k+m+2:ℝ)*q := by
  have l := Threshold.supply_mono k (m+1) (f := fun _ => 0)
    continuous_const (G.floor_cont q) (fun _ hx => G.floor_nonneg hq.1 hx)
  rw [Threshold.supplied,Threshold.supplied] at l
  have he : aggregate k m (fun _ => 0) = 0 := by simp [aggregate]
  rw [he] at l
  have hi := (cap_range hq.1 hq.2 (k+m+2) (k+1)).2
  push_cast at hi
  exact (sub_le_self _ l).trans ((mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (m:ℝ)+2 by positivity)).trans (le_of_eq (by ring)))

theorem bounded (k : ℕ) : BddAbove (G.tests k) := by
  refine ⟨((m:ℝ)+2)*(k+m+2:ℝ),?_⟩
  rintro a (rfl | ⟨q,hq,rfl⟩)
  · positivity
  · exact (div_le_iff₀ hq.1).mpr (G.gap_bound k ⟨hq.1.le,hq.2⟩)

theorem debit_nonneg (k : ℕ) : 0 ≤ G.debit k :=
  le_csSup (G.bounded k) (mem_insert _ _)

theorem payment (k : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    G.gap k q ≤ q*G.debit k := by
  rcases hq.1.eq_or_lt with h | h
  · simpa [← h] using G.gap_bound k hq
  rw [mul_comm,← div_le_iff₀ h]
  exact le_csSup (G.bounded k) (Or.inr ⟨q,⟨h,hq.2⟩,rfl⟩)

theorem least (k : ℕ) {z : ℝ} (hz : 0 ≤ z) (h : ∀ q ∈ Icc (0:ℝ) 1, G.gap k q ≤ q*z) :
    G.debit k ≤ z := by
  refine csSup_le ⟨_,mem_insert (0:ℝ) _⟩ ?_
  rintro a (rfl | ⟨q,hq,rfl⟩)
  · exact hz
  · rw [div_le_iff₀ hq.1,mul_comm]
    exact h q ⟨hq.1.le,hq.2⟩

theorem debit_zero (k : ℕ) : G.debit k = 0 ↔ G.sufficient k := by
  constructor
  · intro h q hq
    simpa only [h,mul_zero] using G.payment k hq
  · intro h
    exact le_antisymm (G.least k le_rfl (fun q hq => by rw [mul_zero]; exact h q hq))
      (G.debit_nonneg k)

end
end Prophet58.Tilt.Profile
