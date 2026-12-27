import Direct.BudgetRestricted

/-! Settling a block by a literal test or skipping a redundant question. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {F : Family I J} {i : I} {j : J} {law : (I → Bool) → Bool → Prop}
    {a c : ℕ}

/-- Two cofactor answers are constant. Keep the actual query only
when the constants differ. -/
theorem final_step (rep : ∀ k, Represented (F k))
    (e : best (pin (F i) j false) = 0) (h : best (pin (F i) j true) = 0)
    (l : Strategy (cut F i j false) law a)
    (r : Strategy (cut F i j true) law c) :
    Strategy F law (combine a c) := by
  obtain ⟨p,hp⟩ := best_zero (pin_rep (rep i) j false) e
  obtain ⟨q,hq⟩ := best_zero (pin_rep (rep i) j true) h
  obtain ⟨u,fu,ou,mu,wu,cu⟩ := lift_closed rep false e l
  obtain ⟨v,fv,ov,mv,wv,cv⟩ := lift_closed rep true h r
  have data (x : J → Bool) : F i x = if x j then q else p := by
    by_cases b : x j = true
    · have z := hq x
      rw [pin, ← b, Function.update_eq_self] at z
      simp [b, z]
    · have d : x j = false := by cases t : x j <;> simp_all
      have z := hp x
      rw [pin, ← d, Function.update_eq_self] at z
      simp [b, z]
  have val (z : I × J → Bool) :
      labels F z i = if z (i,j) then q else p :=
    data (fun k => z (i,k))
  have fee : price F i = 0 := by
    have d := pin_join (rep i) j
    rw [e,h] at d
    rw [price]
    exact Nat.sub_eq_zero_of_le (show best (F i) ≤ 1 by simpa [combine] using d)
  by_cases same : p = q
  · refine ⟨u,fu,ou,wu.trans (sides a c).1,fun z => ?_⟩
    have keys : labels F (Function.update z (i,j) false) = labels F z := by
      funext k
      by_cases ik : k = i
      · subst k
        simp [val,same]
      rw [← labels_pin]
      exact labels_agree _ _ _ _ _ ik
    simpa only [keys] using cu (Function.update z (i,j) false) (Function.update_self ..)
  have li : live F i := by
    by_contra g
    obtain ⟨d,dd⟩ := best_zero (rep i) (Nat.eq_zero_of_le_zero
      (Nat.le_of_not_gt g))
    have dp := hp (fun _ => false)
    have dq := hq (fun _ => true)
    rw [pin, dd] at dp dq
    exact same (dp.symm.trans dq)
  cases ep : p <;> cases eq : q <;> try (exact (same (ep.trans eq.symm)).elim)
  · refine ⟨.ask i u v,?_,?_,?_,?_⟩
    · exact ⟨fu,fv,mu,mv⟩
    · exact ⟨li,ou,ov⟩
    · rw [Tree.weight, fee, zero_add]
      exact combine_mono wu wv
    · intro z
      rw [Tree.read, val]
      cases b : z (i,j)
      · simpa only [ep,eq,Bool.false_eq_true,if_false] using cu z b
      · simpa only [ep,eq,if_true] using cv z b
  · refine ⟨.ask i v u,?_,?_,?_,?_⟩
    · exact ⟨fv,fu,mv,mu⟩
    · exact ⟨li,ov,ou⟩
    · rw [Tree.weight, fee, zero_add]
      have h0 := combine_mono wv wu
      have h1 : combine c a = combine a c := by unfold combine; split_ifs <;> omega
      rw [h1] at h0
      exact h0
    · intro z
      rw [Tree.read, val]
      cases b : z (i,j)
      · simpa only [ep,eq,if_true,Bool.false_eq_true,if_false] using cu z b
      · simpa only [ep,eq,if_true,Bool.false_eq_true,if_false] using cv z b

end Direct.Budget
