import Prophet58.RankBudget

/-! Variation of the conditional rank law on arbitrary finite trees. -/
namespace Prophet58.Rank
noncomputable section
open Finset
variable {M j b : ℕ} {h l y r p w z d cap : ℝ} {t : Tree} {v : Vec}
set_option maxHeartbeats 1200000

def deviation (M b : ℕ) (y : ℝ) (v : Vec) (t : Tree) :=
  avg t (fun u => distance M (posterior M t b y v u))

theorem zero_state (a : Legal M cap b y t) (e : y=0) (v : Vec) :
    deviation M b y v t = distance M v := by
  induction a generalizing v with
  | full | forced =>
    unfold deviation
    have z (b : ℕ) : finish b 0 v = v := by
      funext i
      unfold finish
      split <;> simp [put,pad]
    simp only [avg,posterior,e,z]
  | @step b y p w s t hy hu hp hc hq hz rule ll rr sl sr =>
    have x : w=0 ∧ feedback (M-2) w=0 := by
      rcases rule with eq|g
      · linarith only [e,eq,req_pos hp.le hq ll.range.1 rr.range.1]
      exact g.2
    have v₀ : up p (factor M y p w) = 1 := by simp [up,factor,jump,e,x.1]
    have v₁ : down p (factor M y p w) = 1 := by simp [down,factor,jump,e,x.1]
    have v₂ : debit y p = 0 := by simp [debit,e]
    have v₃ : mult 1 v=v := by ext i;simp [mult]
    have v₄ : put b 0 v=v := by ext i;simp [put]
    rw [deviation,avg]
    simp only [posterior,v₀,v₁,v₂,v₃,v₄]
    change mix p (deviation M (b+1) w v s) (deviation M b (feedback (M-2) w) v t) = _
    rw [sl x.1,sr x.2]
    unfold mix
    ring

theorem pass_estimate (hm : 3 ≤ M) (a : Legal M cap b z t)
    (hv : State M (b+1) y v) (g : Rule M y p w z d r)
    (hh : 0 < h) (hl : 0 < l) (j : ℕ)
    (ih : ∀ {u : Vec}, State M b z u →
      deviation M b z u t ≤ risk M b z (energy M u) h l (min (j+1) b)) :
    deviation M b z (put b d (mult (down p r) v)) t ≤
      risk M (b+1) (z+d) ((down p r)^2*energy M v) h l (min (j+1) b) := by
  rcases g.cases with f|⟨f₁,f₂⟩
  · have e : mult (down p r) v b=0 := by simp [mult,hv.initial b (by omega)]
    have u := ih (hv.right g)
    rw [energy_put (show b < M from hv.size) _ e,energy_mult,f,one_pow,advance] at u
    rw [f]
    exact u
  rw [zero_state a f₂]
  have A : State M (b+1) (z+d) (mult (down p r) v) := by
    refine ⟨hv.size,?_,?_,fun i => mul_nonneg
        (g.down_nn (by exact_mod_cast (show 1 ≤ M by omega))) (hv.nonneg i)⟩
    · rw [mass_mult,hv.total,mul_comm,g.rj]
      ring
    intro i e
    simp [mult,hv.initial i e]
  rw [f₂,zero_add] at A ⊢
  have u := settle_clip A g.he hh
  rw [energy_mult] at u
  exact u.trans (end_le (by exact_mod_cast hm) (by positivity)
    (mul_nonneg (sq_nonneg _) (positive_energy M v)) hh hl _)

theorem estimate (hm : 3 ≤ M) (a : Legal M cap b y t) (u : Fits j b t)
    (hv : State M b y v) (hh : 0 < h) (hl : 0 < l) :
    deviation M b y v t ≤ risk M b y (energy M v) h l (min j b) := by
  induction u generalizing y v with
  | full | forced =>
    refine (settle_full hv a.range.1 hh (by omega)).trans ?_
    exact end_le (by exact_mod_cast hm) (by positivity) (positive_energy M v) hh hl _
  | @step j b s t p w z hs ht il ir =>
    cases a with
    | step hy hu hp hc hq _ rule left right =>
      have g := next_rule (by omega) hy hu hp hq left.range.1 left.range.2 rule
      have us := il left (hv.left g)
      rw [energy_mult,Nat.cast_succ] at us
      have ur := pass_estimate hm right hv g hh hl j (fun z => ir right z)
      rw [deviation,avg,Nat.cast_succ]
      simp only [posterior]
      exact (mix_mono hp.le hq.le us ur).trans
        (g.together (by exact_mod_cast hm) j b (by positivity) (positive_energy M v) hh hl)

end
end Prophet58.Rank
