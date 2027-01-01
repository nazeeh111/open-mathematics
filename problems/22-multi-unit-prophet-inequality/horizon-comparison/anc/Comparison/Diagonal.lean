import Prophet58.Calibrated

/-! Prices along a fixed pass budget decrease strictly with the number
of places. All optimal cutoff labels at the higher price lie below
all optimal cutoff labels at the lower price. -/
namespace Prophet58.Threshold
noncomputable section
open Set MeasureTheory

set_option maxHeartbeats 3600000
set_option maxRecDepth 5500

namespace Maximizer
variable {k m i j : ℕ} (A : Maximizer k m)

def slope (i j : ℕ) := dp A.f i (j+1) - dp A.f i j

theorem capped_action (h : A.p < 1) (i j : ℕ) :
    ∃ q ∈ unit, q < 1 ∧
      dp A.f (i+1) (j+1) = A.f q + mix q (dp A.f i j) (dp A.f i (j+1)) := by
  obtain ⟨q,hq,eq,_⟩ := attains A.cont (dp A.f i j) (dp A.f i (j+1))
  rcases hq.2.eq_or_lt with r|r
  · subst q
    have v : A.p ∈ unit := ⟨A.pos.le,h.le⟩
    refine ⟨A.p,v,h,le_antisymm ?_ (lower A.cont i j v)⟩
    rw [dp,eq,reward,A.start]
    have pos : 0 < A.f 1 := A.nn.trans_lt A.strict
    have e := slot_mono A.cont (a:=1) ⟨zero_le_one,le_rfl⟩ pos i j
    unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr e)]
  exact ⟨q,hq,r,by rw [dp,eq];rfl⟩

theorem interlace (h : A.p < 1) (i : ℕ) :
    ∀ j < i, A.slope (i+1) (j+1) < A.slope i j ∧
      A.slope i j ≤ A.slope (i+1) j := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hp : 0 < A.f 1 := A.nn.trans_lt A.strict
    have dec : ∀ j < i+1, A.slope (i+1) (j+1) < A.slope (i+1) j := by
      intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with g|g
      · exact (ih j g).1.trans_le (ih j g).2
      subst j
      have u : A.slope (i+1) (i+1) = 0 := by
        unfold slope
        rw [enough A.cont (a:=1) ⟨zero_le_one,le_rfl⟩ (fun _ h => A.mono h.2) _ _ (by omega),
          enough A.cont (a:=1) ⟨zero_le_one,le_rfl⟩ (fun _ h => A.mono h.2) _ _ le_rfl,
          sub_self]
      rw [u]
      exact sub_pos.mpr (strict_slot A.cont (a:=1) ⟨zero_le_one,le_rfl⟩ hp
        (fun _ h => A.mono h.2) A.strict (Nat.lt_succ_self i))
    intro j hj
    constructor
    · obtain ⟨q,hq,h1,e⟩ := A.capped_action h (i+1) (j+1)
      have u := lower A.cont (i+1) j hq
      have v := mul_pos (sub_pos.mpr h1) (sub_pos.mpr (dec j hj))
      unfold slope at *
      unfold mix at e u
      linarith only [e,u,v]
    cases j with
    | zero =>
      simp only [slope,slot_zero,sub_zero]
      exact time_mono A.cont (a:=1) ⟨zero_le_one,le_rfl⟩ hp _ _
    | succ j =>
      obtain ⟨q,hq,_,e⟩ := A.capped_action h (i+1) j
      have u := lower A.cont (i+1) (j+1) hq
      have v := mul_nonneg hq.1 (sub_nonneg.mpr (dec j (by omega)).le)
      unfold slope at *
      unfold mix at e u
      linarith only [e,u,v]

theorem diagonal (h : A.p < 1) {r j : ℕ} (g : j < r) (b : ℕ) :
    A.slope (r+1+b) r < A.slope (j+1+b) j := by
  have a (x : ℕ) : A.slope (x+1+1+b) (x+1) < A.slope (x+1+b) x := by
    rw [show x+1+1+b=x+1+b+1 by omega]
    exact (A.interlace h _ x (by omega)).1
  exact (strictAnti_nat_of_succ_lt (f:=fun x => A.slope (x+1+b) x) a) g

end Maximizer

#print axioms Maximizer.diagonal
end
end Prophet58.Threshold
