import GTZ.Algebra
import GTZ.Cuts

/-!
Soundness of the executable calculation, including outward rounding, all
five passes, closed bisection and the treatment of an unresolved leaf.
The proof never imports a Boolean or uses a compiler reduction axiom.
-/
noncomputable section
namespace GTZ
open Matrix
namespace Grid

theorem dilate {a b c d t : ℝ} (ht : 0 ≤ t)
    (h : Admissible a b c d) : Admissible (t*a) (t*b) (t*c) (t*d) :=
  h.elim (fun h₁ => Or.inl (by linarith only [mul_nonpos_of_nonneg_of_nonpos ht h₁]))
    fun h₂ => Or.inr ⟨by linarith only [mul_le_mul_of_nonneg_left h₂.1 ht],
      by linarith only [mul_le_mul_of_nonneg_left h₂.2 ht]⟩

theorem scaled_filters {p : Vector20} (h : Filters (squares p)) :
    Filters (squares (point p)) :=
  have e : squares (point p) = fun i => M^2 * squares p i :=
    funext fun i => mul_pow _ _ _
  fun i => by
    rw [e]
    simp only [nearSum, ← Finset.mul_sum]
    exact dilate (sq_nonneg M) (h i)

variable {p : Vector20} {v : Box}

theorem contract_sound (hc : Coordinates p) (hf : Filters (squares p))
    (ho : OrderedBox p) (hv : Has v (point p)) (k : Nat) :
    Returns (point p) (contract v k) := by
  induction k generalizing v with
  | zero => exact ⟨v,rfl,hv⟩
  | succ k ih =>
    have ha := algebra_preserves hv hc ho
    obtain ⟨q, he, hq⟩ := cuts_sound (scaled_filters hf) ha.squares labels
    have hw := ha.lifted hq
    rw [contract]
    simp only [if_pos ha.consistent,he,if_pos hw.consistent]
    split
    next => exact ⟨_,rfl,hw⟩
    next => exact ih hw

theorem both_children {a b : Nat}
    (h : (if a = 0 then 0 else if b = 0 then 0 else 1+a+b) ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 :=
  have ha : a ≠ 0 := fun e => h (if_pos e)
  ⟨ha,fun e => h ((if_neg ha).trans (if_pos e))⟩

theorem visit_sound (hc : Coordinates p) (hf : Filters (squares p)) (ho : OrderedBox p)
    (hv : Has v (point p)) (k : Nat) (hk : visit v k ≠ 0) : ∃ s : Shape, s.contains p := by
  induction k generalizing v with
  | zero => exact absurd rfl hk
  | succ k ih =>
    obtain ⟨w,he,hw⟩ := contract_sound hc hf ho hv 5
    rw [visit, he] at hk
    by_cases ht : terminal w = true
    · exact terminal_sound hw ht
    · simp only [if_neg ht] at hk
      split at hk
      next => exact absurd rfl hk
      next =>
        have h := both_children hk
        exact (hw.split (widest w) (middle (w.get (widest w)))).elim
          (fun left => ih left h.1) fun right => ih right h.2

/-- Any successful traversal proves the universal finite-box statement.
An insufficient recursion budget returns zero and cannot be used here. -/
theorem box_cover_of_check {k : Nat} (h : 0 < check k) : BoxCover :=
  fun _ hc hb hf ho => visit_sound hc hf ho (initial hc hb ho) k h.ne'

end Grid

/-- The only external input is one closed natural-number calculation. -/
theorem real_six_three_of_check (h : 0 < Grid.check 121)
    (U : Matrix (Fin 6) (Fin 3) ℝ) (hU : Uᵀ * U = 1) :
    ∃ π : Split, ∀ x : V, energy x ≤ 6 * energy (topRows U π *ᵥ x) :=
  real_six_three_of_box_cover (Grid.box_cover_of_check h) U hU

end GTZ
