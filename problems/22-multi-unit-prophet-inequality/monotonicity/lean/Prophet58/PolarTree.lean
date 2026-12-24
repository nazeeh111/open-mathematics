import Prophet58.GateComplete

/-! Realizing the cost on a marked tree as the expectation of a
policy in the cutoff problem, with matching integer budgets. -/
namespace Prophet58.Polar
noncomputable section
open Gate

variable {m j b : ℕ} {y cap : ℝ} {t : Tree}

theorem tree (fit : Fits j b t)
    (valid : Valid ((m:ℝ)+2) cap (feedback m) b y t) :
    Pay m cap j b y (cost y t) := by
  induction fit generalizing y with
  | full b => exact .empty b y
  | forced k c => exact .endtime k y
  | @step k b s r p w z hs hr ih it =>
    cases valid with
    | step _ _ hp hcap _ _ rule left right =>
      simp only [cost]
      have h := Pay.node hp.le hcap left.range.1 left.range.2 (ih left) (it right)
      rcases rule with e|⟨hy,hw,hz⟩
      · rw [e]
        exact h
      rcases hy.eq_or_lt with e|l
      · have e' : y = req p w (feedback m w) := by
          rw [e]
          unfold req mix
          rw [hz,hw]
          ring
        rw [e']
        exact h
      rw [zero_cost left hw,zero_cost right hz,show mix p 0 0 = 0 by simp [mix]]
      exact .clip k b hp.le hcap l

theorem tree_bound (pc : cap ≤ 1) (fit : Fits j (m+2) t)
    (valid : Valid ((m:ℝ)+2) cap (feedback m) (m+2) ((m:ℝ)+2) t) :
    cost ((m:ℝ)+2) t ≤ sSup (attainable j m cap) := by
  have upper : BddAbove (attainable j m cap) :=
    ⟨Gate.value j (((m:ℝ)+2)-((m+2:ℕ):ℝ)),fun _ h => pay_bound pc h⟩
  exact le_csSup upper (tree fit valid)

end
end Prophet58.Polar
