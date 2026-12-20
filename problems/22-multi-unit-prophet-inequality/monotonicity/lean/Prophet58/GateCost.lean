import Prophet58.GateSlope
import Prophet58.Simulation
import Prophet58.BulkIntegral

/-! The cost bound for the two actual budgets of a deletion tree. -/
namespace Prophet58.Gate
noncomputable section

theorem step (m j b : ℕ) {w p : ℝ} (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2)
    (hp : 0 ≤ p) :
    mix p (value j (w-(b+1))) (value (j+1) (feedback m w-b)) ≤
      value (j+1) (req p w (feedback m w)-(b+1)) := by
  obtain ⟨d,hd,e,h⟩ := Pair.chart m hw hu
  have r : 0 ≤ 1+feedback m w-w ∧ 1+feedback m w-w ≤ 1 := by
    rw [h,e]
    exact Bulk.jump_range m hd
  let x := req p w (feedback m w)-(b+1)
  have l := envelope j x hp r.1 r.2
  rw [show x-(1-p)*(1+feedback m w-w)=w-(b+1) by unfold x; rw [req_left]; ring,
      show x+p*(1+feedback m w-w)=feedback m w-b by unfold x; rw [req_right]; ring] at l
  exact l

theorem cost_bound {m j b : ℕ} {y cap : ℝ} {t : Tree}
    (fit : Fits j b t) (valid : Valid ((m:ℝ)+2) cap (feedback m) b y t) :
    cost y t ≤ value j (y-b) := by
  induction fit generalizing y with
  | full b => exact value_nonneg 0 _
  | forced k c => simpa only [cost,Nat.cast_zero,sub_zero] using value_ge (k+1) y
  | @step k b s r p w z hs hr ih it =>
    cases valid with
    | step _ _ hp _ hp1 _ rule left right =>
      simp only [cost,Nat.cast_succ]
      rcases rule with a|c
      · rw [a]
        exact (mix_mono hp.le hp1.le (by simpa only [Nat.cast_succ] using ih left)
          (it right)).trans (step m k b left.range.1 left.range.2 hp.le)
      · rw [zero_cost left c.2.1,zero_cost right c.2.2]
        simpa [mix] using value_nonneg (k+1) (y-(b+1))

theorem poisson_bound {m k : ℕ} {cap : ℝ} {t : Tree}
    (fit : Fits k (m+2) t)
    (valid : Valid ((m:ℝ)+2) cap (feedback m) (m+2) ((m:ℝ)+2) t) :
    cost ((m:ℝ)+2) t ≤ k * ((k:ℝ)^k * Real.exp (-(k:ℝ)) / (k.factorial:ℝ)) := by
  have a := cost_bound fit valid
  rw [Nat.cast_add,Nat.cast_ofNat,sub_self,at_root] at a
  exact a

end
end Prophet58.Gate
