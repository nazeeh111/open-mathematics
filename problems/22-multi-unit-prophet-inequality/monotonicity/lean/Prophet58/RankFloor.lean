import Prophet58.RankRate

/-! The last rejection accounts for at least the entire terminal cost
in the numerator of the total variation bound. -/
namespace Prophet58.Rank
noncomputable section
open Finset

variable {M b : ℕ} {y cap : ℝ} {t : Tree} {v : Vec}

theorem last (hm : 0 < M) (s : State M 0 0 v) :
    2*(v 0-1) ≤ distance M v := by
  calc
    2*(v 0-1) = ∑ i ∈ range M, ((if i=0 then 2*(v 0-1) else 0)+1-v i) := by
      rw [sum_sub_distrib,sum_add_distrib,spike hm,sum_const,card_range,nsmul_eq_mul,
        ← mass,s.total]
      ring
    _ ≤ _ := by
      refine sum_le_sum (fun i _ => ?_)
      split
      · subst i
        linarith only [le_abs_self (v 0-1)]
      linarith only [neg_le_abs (v i-1)]

theorem force (hm : 2 ≤ M) (a : Legal M cap b y t) (s : State M b y v)
    (f : b=0 → y=0 ∨ v 0=1) :
    2 * cost y t ≤ deviation M b y v t := by
  induction a generalizing v with
  | full =>
    simp only [cost,mul_zero,deviation,avg]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  | forced hy =>
    simp only [cost,deviation,avg,posterior,finish,if_true]
    rcases f rfl with h|h
    · rw [h,mul_zero]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have e := last (by omega) (s.finish hy (by omega))
    simpa [put,h] using e
  | @step b y p w l r hy hu hp _ hq _ rule left _ il ir =>
    have g := next_rule hm hy hu hp hq left.range.1 left.range.2 rule
    have x := il (s.left g) (by simp)
    have z := ir (s.right g) (by
      intro e
      subst b
      rcases g.cases with u|u
      · exact Or.inr (by simp [put,mult,s.initial 0 (by omega),u])
      exact Or.inl u.2)
    rw [cost,deviation,avg]
    simp only [posterior]
    have u := mix_mono hp.le hq.le x z
    unfold deviation at u
    unfold mix at u ⊢
    linarith only [u]

theorem floor_bound (hm : 2 ≤ M) (a : Legal M cap M M t) :
    cost M t / M ≤ tv M t := by
  have u := force hm a (root M) (by omega)
  unfold deviation at u
  have pos : 0 < M := by omega
  rw [tv,div_le_div_iff₀ (by positivity : (0:ℝ)<M) (by positivity : (0:ℝ)<2*M)]
  unfold law
  linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) M)]

end
end Prophet58.Rank
