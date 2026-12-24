import Direct.CrownOffset

/-! When every single move kills the section, every module must contain both kinds of changes. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {S M : Finset I} {f : Fb I}
    {x y : Input I} {k : I} {b : Bool}

def arrives (x y : Input I) (i : I) (b : Bool) : Prop := x i ≠ y i ∧ y i = b

/-- If the two contexts differ only in one direction, every intermediate
section is live. This version singles out a single-coordinate step. -/
theorem intermediate (h : increasing f) (a : live (slice f S x)) (e : live (slice f S y))
    (going : ∀ i, x i ≠ y i → y i = b) (step : y k = b) :
    live (slice f S (pin x k b)) := by
  by_contra dead
  obtain ⟨v,hv⟩ := endpoints e (!b)
  have stay := moved_color h a dead v
  have between : ∀ i, pin x k b i ≠ y i → y i = b := by
    intro i bad
    by_cases m : i = k
    · exact m.symm ▸ step
    exact going _ (by simpa only [pin,if_neg m] using bad)
  have lifted : ∀ i, splice S v (pin x k b) i ≠ splice S v y i → splice S v y i = b := by
    intro i
    by_cases hi : i ∈ S
    · simp [splice,hi]
    simpa only [splice,if_neg hi] using between i
  cases b
  · have t := h (splice S v y) (splice S v (pin x k false)) (by
      intro i p
      by_contra no
      exact Bool.false_ne_true ((lifted i (fun eq => no (eq.trans p))).symm.trans p)) hv
    exact Bool.false_ne_true (stay.symm.trans t)
  have t := h (splice S v (pin x k true)) (splice S v y) (by
    intro i p
    by_cases q : splice S v (pin x k true) i = splice S v y i
    · exact q.symm.trans p
    exact lifted i q) stay
  exact Bool.false_ne_true (hv.symm.trans t)

theorem both_colors (h : increasing f) (sub : S ⊆ M) (ok : moduleOn f M)
    (a : live (slice f S x)) (e : live (slice f S y))
    (diff : slice f S x ≠ slice f S y)
    (stuck : ∀ i, x i ≠ y i → ¬ live (slice f S (pin x i (y i)))) (b : Bool) :
    ∃ i ∈ M, arrives x y i b := by
  let z := splice M y x
  have ze : slice f S z = slice f S y := block_restore sub ok e a
  have zl : live (slice f S z) := by rw [ze]; exact e
  have neq : x ≠ z := by intro eq; exact diff ((congrArg (slice f S) eq).trans ze)
  have where_diff (i : I) (p : x i ≠ z i) : i ∈ M ∧ z i = y i := by
    by_cases im : i ∈ M
    · exact ⟨im,by simp [z,splice,im]⟩
    exact (p (by simp [z,splice,im])).elim
  by_contra no
  have allsame : ∀ i, x i ≠ z i → z i = !b := by
    intro i p
    obtain ⟨im,eq⟩ := where_diff i p
    have ne : z i ≠ b := fun e' => no ⟨i,im,(fun r => p (r.trans eq.symm)),eq.symm.trans e'⟩
    cases e' : z i <;> cases b <;> simp [e'] at ne ⊢
  obtain ⟨i,p⟩ := Function.ne_iff.mp neq
  obtain ⟨_,eq⟩ := where_diff i p
  have q := intermediate h a zl allsame (allsame i p)
  rw [← allsame i p,eq] at q
  exact stuck i ((fun r => p (r.trans eq.symm))) q

end Direct.Crown
