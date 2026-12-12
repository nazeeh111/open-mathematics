import GTZ.Frontier

/-!
Kernel proof that successful jobs certify exactly the same count as the
unsplit traversal. Both the visit budget and the cut depth are arbitrary.
-/
namespace GTZ.Grid.Frontier

theorem plan_value (d : Nat) (p : Box) (k : Nat) :
    (plan d p k).value = visit p k := by
  induction d generalizing p k with
  | zero => rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [plan,visit]
      cases h : contract p 5 with
      | none => rfl
      | some v =>
        by_cases ht : terminal v = true
        · simp only [if_pos ht]
          rfl
        · simp only [if_neg ht]
          by_cases hw : (v.get (widest v)).hi - (v.get (widest v)).lo < 2
          · simp only [if_pos hw]
            rfl
          · simp only [if_neg hw,value,ih]

private theorem total_append (l r : List Nat) :
    (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a b ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem positive_sum (s : Frontier) (h : ∀ j ∈ s.jobs, 0 < j.run) :
    0 < s.value ∧ s.value = s.initialNodes + (s.jobs.map Job.run).sum := by
  induction s with
  | closed => exact ⟨Nat.zero_lt_one,rfl⟩
  | task j =>
    have hj := h j (List.mem_cons_self)
    exact ⟨hj,by simp [value,initialNodes,jobs]⟩
  | pair l r il ir =>
    have hl := il (fun j hj => h j (List.mem_append_left _ hj))
    have hr := ir (fun j hj => h j (List.mem_append_right _ hj))
    simp only [value,if_neg (Nat.ne_of_gt hl.1),if_neg (Nat.ne_of_gt hr.1),
      initialNodes,jobs,List.map_append,total_append]
    omega

theorem check_decomposed (d k : Nat)
    (h : ∀ j ∈ (plan d start k).jobs, 0 < j.run) :
    0 < check k ∧
    check k = (plan d start k).initialNodes + ((plan d start k).jobs.map Job.run).sum := by
  have ok := positive_sum (plan d start k) h
  rw [plan_value] at ok
  exact ok

end GTZ.Grid.Frontier
