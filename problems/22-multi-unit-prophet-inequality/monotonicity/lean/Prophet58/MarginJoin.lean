import Prophet58.MarginBox

/-! Combine two consecutive parts of the sweep in the rejection budget. -/
namespace Prophet58.Margin

variable {first a b c z : ℕ} {last : ℕ → ℕ} {xs ys : List Strip}

theorem extend_start (h : cover first last c a xs = true) (ha : a ≤ z) :
    cover first last c z xs = true := by
  cases xs with
  | nil => simp only [cover,decide_eq_true_eq] at *; omega
  | cons s u =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨Nat.le_trans h.1.1 ha,h.1.2⟩,h.2⟩

theorem join (h : cover first last b a xs = true) (g : cover first last c (b+1) ys = true) :
    cover first last c a (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    simp only [cover,decide_eq_true_eq] at h
    exact extend_start g h
  | cons s u ih =>
    simp only [List.cons_append,cover,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨h.1,ih h.2⟩

end Prophet58.Margin
