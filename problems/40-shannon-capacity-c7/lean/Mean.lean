import Std

/-!
A discrete proof of the product criterion. The same denominator b
is used for all the reciprocal factors. Repetitions encode integral
frequencies after clearing denominators.
-/
namespace C7.Mean

theorem perm_sum {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp only [List.sum_cons,Nat.add_left_comm y x]
  | trans _ _ first second => exact first.trans second

theorem perm_prod {l r : List Nat} (p : l.Perm r) : l.prod = r.prod := by
  induction p with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp only [List.prod_cons,Nat.mul_left_comm y x]
  | trans _ _ first second => exact first.trans second

theorem lo_sum (b : Nat) (l : List Nat) (h : ∀ x ∈ l, b ≤ x) :
    b*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,Nat.mul_succ,List.sum_cons,Nat.add_comm _ b]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem hi_prod (b : Nat) (l : List Nat) (h : ∀ x ∈ l, x ≤ b) :
    l.prod ≤ b^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,Nat.pow_succ,List.prod_cons,Nat.mul_comm _ b]
    exact Nat.mul_le_mul (h _ (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem rebalance {a b c : Nat} (lo : a ≤ b) (hi : b ≤ c) :
    c*a ≤ b*(c-b+a) := by
  have z := Nat.mul_le_mul_left (c-b) lo
  rw [Nat.mul_add, Nat.mul_comm b (c-b)]
  rw [← Nat.sub_add_cancel hi,Nat.add_mul]
  simpa only [Nat.add_sub_cancel] using Nat.add_le_add_right z (b*a)

theorem amgm (b : Nat) (l : List Nat) (h : l.sum ≤ b*l.length) :
    l.prod ≤ b^l.length := by
  induction lenEq : l.length generalizing l with
  | zero =>
    cases l
    · simp
    · simp at lenEq
  | succ n ih =>
    by_cases high : ∃ c ∈ l, b < c
    · obtain ⟨c,hc,gt⟩ := high
      let t := l.erase c
      have p : l.Perm (c::t) := List.perm_cons_erase hc
      rw [perm_sum p,p.length_eq,List.sum_cons,List.length_cons,Nat.mul_succ] at h
      have low : ∃ a ∈ t, a < b := by
        apply Classical.byContradiction
        intro no
        have tt : ∀ a ∈ t, b ≤ a := by
          intro a ha
          exact Nat.le_of_not_lt (fun hh => no ⟨a,ha,hh⟩)
        have u := lo_sum b t tt
        omega
      obtain ⟨a,ha,lt⟩ := low
      let r := t.erase a
      have q : t.Perm (a::r) := List.perm_cons_erase ha
      rw [perm_sum q,q.length_eq,List.sum_cons,List.length_cons,Nat.mul_succ] at h
      rw [p.length_eq,List.length_cons,q.length_eq,List.length_cons] at lenEq
      have step : ((c-b+a)::r).sum ≤ b*((c-b+a)::r).length := by
        rw [List.sum_cons,List.length_cons,Nat.mul_succ]
        omega
      have take := ih ((c-b+a)::r) step (by rw [List.length_cons]; omega)
      rw [List.prod_cons] at take
      rw [perm_prod p,List.prod_cons,perm_prod q,List.prod_cons,← Nat.mul_assoc]
      calc
        _ ≤ b*(c-b+a)*r.prod := Nat.mul_le_mul_right _ (rebalance (Nat.le_of_lt lt) (Nat.le_of_lt gt))
        _ = (c-b+a)*r.prod*b := by rw [Nat.mul_assoc,Nat.mul_comm b]
        _ ≤ b^n*b := Nat.mul_le_mul_right _ take
        _ = _ := (Nat.pow_succ _ _).symm
    · rw [← lenEq]
      apply hi_prod
      exact fun x hx => Nat.le_of_not_lt (fun hh => high ⟨x,hx,hh⟩)

theorem strict (b : Nat) (l : List Nat) (h : l.sum < b*l.length) :
    l.prod < b^l.length := by
  have ha : ((b+1)::l).sum ≤ b*((b+1)::l).length := by
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega
  have hyp := amgm b _ ha
  rw [List.prod_cons,List.length_cons,Nat.pow_succ, Nat.mul_comm _ b] at hyp
  by_cases zero : l.prod = 0
  · rw [zero]
    apply Nat.pow_pos
    by_cases e : b=0
    · simp [e] at h
    · omega
  · exact Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b)
        (Nat.pos_of_ne_zero zero)) hyp)

end C7.Mean
