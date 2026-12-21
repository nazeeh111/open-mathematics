import Direct.FanPivots

/-! Finite diameters amplify through disjoint blocks, by repeated differences. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 2000000

abbrev Pole := ℂ × ℂ

/-- The alternatives in different positions may be chosen independently. -/
inductive corner : List Pole → List ℂ → Prop
  | nil : corner [] []
  | lo {p : Pole} {ps xs} : corner ps xs → corner (p::ps) (p.1::xs)
  | hi {p : Pole} {ps xs} : corner ps xs → corner (p::ps) (p.2::xs)

def volume : List Pole → ℝ
  | [] => 1
  | p::ps => (‖p.1-p.2‖ / 2) * volume ps

theorem volume_pos (l : List Pole) : 0 ≤ volume l := by
  induction l with
  | nil => simp [volume]
  | cons p ps h =>
    rw [volume]
    exact mul_nonneg (by positivity) h

theorem strip (g k : ℕ) (p : Pole) (xs : List ℂ) :
    ‖p.1-p.2‖ * ‖gap (g+1) k xs‖ ≤
      ‖gap g k (p.1::xs)‖ + ‖gap g k (p.2::xs)‖ := by
  rw [← norm_mul,← gap_step]
  exact norm_sub_le _ _

theorem multiply (k : ℕ) (ps : List Pole) (ys : List ℂ) (g : ℕ) (C B : ℝ)
    (cp : 0 ≤ C)
    (h : ∀ xs, corner ps xs → C * ‖gap g k (xs++ys)‖ ≤ B) :
    C * volume ps * ‖gap (g+ps.length) k ys‖ ≤ B := by
  induction ps generalizing g C with
  | nil =>
    simpa only [volume,List.length_nil,Nat.add_zero,mul_one,List.nil_append] using h [] .nil
  | cons p ps ih =>
    have q := ih (g+1) (C * (‖p.1-p.2‖/2)) (by positivity) (by
      intro xs hx
      have l := h _ (.lo hx)
      have r := h _ (.hi hx)
      rw [List.cons_append] at l r
      have s := mul_le_mul_of_nonneg_left (strip g k p (xs++ys)) cp
      linarith)
    rw [volume,List.length_cons,show g + (ps.length+1) = g+1+ps.length by omega]
    rw [← mul_assoc]
    exact q

/-- Half the diameter controls the product of half differences. -/
theorem variation (k : ℕ) (p : Pole) (ps : List Pole) (ys : List ℂ) (B : ℝ)
    (h : ∀ x y, corner (p::ps) x → corner (p::ps) y →
      ‖pass k (x++ys) - pass k (y++ys)‖ ≤ 2 * B) :
    volume (p::ps) * ‖gap (p::ps).length k ys‖ ≤ B := by
  have q := multiply k ps ys 1 (‖p.1-p.2‖/2) B (by positivity) (by
    intro xs hx
    have e := h _ _ (.lo hx) (.hi hx)
    simp only [List.cons_append] at e
    change ‖gap 0 k (p.1::(xs++ys)) - gap 0 k (p.2::(xs++ys))‖ ≤ 2 * B at e
    rw [gap_step,norm_mul] at e
    linarith)
  rw [volume,List.length_cons, Nat.add_comm ps.length 1]
  exact q

theorem grow_box (k : ℕ) (ps : List Pole) (ys : List ℂ)
    (g : ℕ) (B : ℝ)
    (h : ∀ xs, corner ps xs → ‖gap g k (xs++ys)‖ ≤ B) :
    volume ps * ‖gap (g+ps.length) k ys‖ ≤ B := by
  simpa only [one_mul] using multiply k ps ys g 1 B zero_le_one
    (fun x a => by rw [one_mul];exact h x a)

end Direct.Fan
