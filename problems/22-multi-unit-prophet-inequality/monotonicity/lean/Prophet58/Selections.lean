import Prophet58.HindsightPay

/-!
The pathwise optimum is the sum of the largest k observations on
nonnegative words. This characterization uses actual subsets of
Fin n and remains valid when observations tie.
-/

namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Filter

variable {n k : ℕ}

theorem at_zero (w : Word (n+1)) : first w = w 0 := rfl
theorem at_succ (w : Word (n+1)) (i : Fin n) : rest w i = w i.succ := rfl

theorem omit_first (s : Finset (Fin n)) : (0 : Fin (n+1)) ∉ s.map (Fin.succEmb n) := by
  simp

theorem sum_rest (s : Finset (Fin n)) (w : Word (n+1)) :
    (∑ i ∈ s.map (Fin.succEmb n), w i) = ∑ i ∈ s, rest w i := by
  rw [Finset.sum_map]
  rfl

theorem Feasible.subset {w : Word n} {v : ℝ} (h : Feasible w k v) :
    ∃ s : Finset (Fin n), s.card ≤ k ∧ (∑ i ∈ s, w i) = v := by
  induction h with
  | empty | stop => exact ⟨∅, by simp⟩
  | @pass n k v w _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    exact ⟨s.map (Fin.succEmb n),by rwa [Finset.card_map],(sum_rest s w).trans he⟩
  | @take n k v w _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    refine ⟨insert 0 (s.map (Fin.succEmb n)),?_,?_⟩
    · rw [Finset.card_insert_of_not_mem (omit_first s),Finset.card_map]
      omega
    · rw [Finset.sum_insert (omit_first s),sum_rest,he,at_zero]

theorem cases_set (s : Finset (Fin (n+1))) :
    ∃ t : Finset (Fin n), s = t.map (Fin.succEmb n) ∨ s = insert 0 (t.map (Fin.succEmb n)) := by
  let t := Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  refine ⟨t,?_⟩
  by_cases h : (0:Fin (n+1)) ∈ s
  · right
    ext i
    cases i using Fin.cases <;> simp [h,t]
  · left
    ext i
    cases i using Fin.cases <;> simp [h,t]

theorem take_subset (w : Word n) (s : Finset (Fin n)) (h : s.card ≤ k) :
    Feasible w k (∑ i ∈ s, w i) := by
  induction n generalizing k with
  | zero =>
    have e : s = ∅ := by ext i; exact Fin.elim0 i
    rw [e,Finset.sum_empty]
    exact .empty _ _
  | succ n ih =>
    cases k with
    | zero =>
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h),Finset.sum_empty]
      exact .stop _
    | succ k =>
      obtain ⟨t,rfl|rfl⟩ := cases_set s
      · rw [Finset.card_map] at h
        rw [sum_rest]
        exact .pass (ih _ _ h)
      · rw [Finset.card_insert_of_not_mem (omit_first t),Finset.card_map] at h
        rw [Finset.sum_insert (omit_first t),sum_rest,← at_zero w]
        exact .take (ih _ _ (Nat.le_of_succ_le_succ h))

def topKSums (w : Word n) (k : ℕ) : Set ℝ :=
  {v | ∃ s : Finset (Fin n), s.card = k ∧ (∑ i ∈ s, w i) = v}

theorem topK (w : Word n) (hn : k ≤ n) (h : ∀ i, 0 ≤ w i) :
    IsGreatest (topKSums w k) (top n k w) := by
  constructor
  · obtain ⟨s,hs,he⟩ := (chosen w k).subset
    obtain ⟨t,ht,_,hc⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ s) hs (by simpa using hn)
    refine ⟨t,hc,le_antisymm (take_subset w t hc.le).prophet_bound ?_⟩
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => h i)
  · rintro _ ⟨s,hs,rfl⟩
    exact (take_subset w s hs.le).prophet_bound

theorem original_prophet (L : Law) (hn : k ≤ n) :
    (∫ w, sSup (topKSums w k) ∂draws L n) = prophet L n k := by
  have h : ∀ᵐ w ∂draws L n, ∀ i, 0 ≤ w i := by
    rw [eventually_all]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => L.μ) (i := i)).eventually L.nn
  rw [← offline]
  exact integral_congr_ae (h.mono (fun w hw => (topK w hn hw).csSup_eq))

def ratioInf (k n : ℕ) := sInf (range fun D : Law =>
  sSup (rewards D n k) / (∫ w, sSup (topKSums w k) ∂draws D n))

theorem original (hn : k ≤ n) : ratioInf k n = val k n := by
  unfold ratioInf val
  apply congrArg sInf
  apply congrArg (fun f : Law → ℝ => range f)
  funext D
  rw [original_prophet D hn,(optimal D n k).csSup_eq]

end
end Prophet58.IID
