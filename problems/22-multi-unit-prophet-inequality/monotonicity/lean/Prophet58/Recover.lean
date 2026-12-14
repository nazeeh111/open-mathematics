import Prophet58.Adapted

/-!
Raw decisions are recoverable from an online payoff. At a given time
evaluate it twice, with the unread suffix set to zero, once including
the current observation and once replacing it by zero. Accept exactly
when this changes the payoff. Zero-valued acceptances can be omitted.
-/

namespace Prophet58.IID
noncomputable section
open MeasureTheory Set
open scoped Classical

variable {n k : ℕ} {g : Word n → ℝ}

def truncateAt (j : ℕ) (w : Word n) : Word n :=
  fun i => if (i:ℕ)<j then w i else 0

def recover (g : Word n → ℝ) : Decisions n :=
  fun i => {w | g (truncateAt (i.val+1) w) ≠ g (truncateAt i.val w)}

theorem truncate_meas (t : ℕ) : Measurable (truncateAt (n := n) t) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h : i.val < t
  · simpa only [truncateAt,if_pos h] using (measurable_pi_apply i : Measurable (fun w : Word n => w i))
  · simpa only [truncateAt,if_neg h] using (measurable_const : Measurable (fun _ : Word n => (0:ℝ)))

theorem recover_meas (h : Measurable g) (i : Fin n) : MeasurableSet (recover g i) :=
  (measurableSet_eq_fun (h.comp (truncate_meas (i.val+1)))
    (h.comp (truncate_meas i.val))).compl

theorem recover_causal (i : Fin n) (v w : Word n)
    (p : ∀ j ≤ i, v j = w j) : v ∈ recover g i ↔ w ∈ recover g i := by
  have e (j : ℕ) (h : j ≤ i.val+1) : truncateAt j v = truncateAt j w := by
    funext l
    by_cases hl : l.val < j
    · simp only [truncateAt,if_pos hl,p l (show l ≤ i by omega)]
    · simp only [truncateAt,if_neg hl]
  simp only [recover,mem_setOf_eq,e _ le_rfl,e i.val (by omega)]

theorem truncate_join (t : ℕ) (x : ℝ) (w : Word n) :
    truncateAt (t+1) (join x w) = join x (truncateAt t w) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [truncateAt]
  | succ i => simp [truncateAt]

theorem truncate_zero (w : Word n) : truncateAt 0 w = 0 := by
  funext i
  simp [truncateAt]

theorem Online.zero_pay (h : Online n k g) : g 0 = 0 := by
  obtain ⟨s,_,e⟩ := (h.feasible 0).subset
  simpa using e.symm

theorem recover_after (g : Word (n+1) → ℝ) (x c : ℝ) :
    after (recover g) x = recover (fun w => g (join x w) - c) := by
  funext i
  ext w
  simp only [after,mem_preimage,recover,mem_setOf_eq,Fin.val_succ,truncate_join,
    ne_eq,sub_left_inj]

theorem Online.recover_bound (h : Online n k g) (w : Word n) :
    spent (recover g) w ≤ k ∧ gain (recover g) w = g w := by
  induction n generalizing k with
  | zero =>
    rw [Online] at h
    simp [h,spent,gain]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Online] at h
      simp [h,spent,gain,recover]
    | succ k =>
      have hz := h.zero_pay
      rw [Online] at h
      obtain ⟨_,s,_,hp,hq⟩ := h
      obtain ⟨x,v,e⟩ : ∃ x v, join x v = w := ⟨_,_,split w⟩
      rw [← e,spent_step,gain_step]
      have a : join x v ∈ recover g 0 ↔ g (join x (0 : Word n)) ≠ 0 := by
        simp only [recover,mem_setOf_eq,Fin.val_zero,truncate_join,truncate_zero,hz]
      by_cases hx : x ∈ s
      · have d := (hp x hx).zero_pay
        have b := sub_eq_zero.mp d
        rw [recover_after g x x]
        obtain ⟨hs,hg⟩ := ih (hp x hx) v
        change g (join x 0) = x at b
        rw [a,b,hg]
        by_cases t : x = 0
        · rw [if_neg (not_not.mpr t),if_neg (not_not.mpr t),zero_add,zero_add]
          exact ⟨Nat.le.step hs,by rw [t,sub_zero]⟩
        · rw [if_pos t,if_pos t,add_sub_cancel]
          exact ⟨by omega,rfl⟩
      · have b := (hq x hx).zero_pay
        have d : join x v ∉ recover g 0 := fun p => (a.mp p) b
        rw [recover_after g x 0,if_neg d,if_neg d,zero_add,zero_add]
        simp only [sub_zero]
        exact ih (hq x hx) v

theorem Online.recovered (h : Online n k g) : Adapted (recover g) k ∧ gain (recover g) = g :=
  ⟨⟨recover_meas h.mble,recover_causal,fun w => (h.recover_bound w).1⟩,
    funext fun w => (h.recover_bound w).2⟩

theorem adapted_iff : Online n k g ↔ ∃ d : Decisions n, Adapted d k ∧ gain d = g := by
  refine ⟨fun h => ⟨recover g,h.recovered⟩,?_⟩
  rintro ⟨d,h,rfl⟩
  exact h.online_rule

def decisionRewards (L : Law) (n k : ℕ) :=
  {z | ∃ d : Decisions n, Adapted d k ∧ (∫ w, gain d w ∂draws L n) = z}

theorem rewards_eq (L : Law) (n k : ℕ) : decisionRewards L n k = rewards L n k := by
  ext z
  constructor
  · rintro ⟨d,h,rfl⟩
    exact ⟨gain d,h.online_rule,rfl⟩
  · rintro ⟨g,h,rfl⟩
    exact ⟨recover g,h.recovered.1,by rw [h.recovered.2]⟩

theorem decision_optimal (L : Law) (n k : ℕ) :
    IsGreatest (decisionRewards L n k) (online L n k) := by
  rw [rewards_eq]
  exact optimal L n k

end
end Prophet58.IID
