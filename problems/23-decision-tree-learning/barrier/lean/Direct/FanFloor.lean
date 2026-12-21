import Direct.FanSides

/-! An explicit lower bound at every terminal mixed vertex. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

/-- In addition to the cube, probe one two-input switch and its conjugate.
At the switch the last side, a conjunction, supplies x squared. -/
def board (s a : ℕ) (ys : List ℂ) : Prop :=
  cube s a ys ∨ ∃ t x, s = t+2 ∧ 1 ≤ a ∧ (x = tip ∨ x = 1-tip) ∧
    ys = List.replicate t 0 ++ [x,x^2]

theorem switch_value (t : ℕ) (x : ℂ) :
    pass 1 (List.replicate t 0 ++ [x,x^2]) = 1 - (1-x)*(1-x^2) := by
  change gap 0 1 _ = _
  rw [add_zeroes]
  simp only [gap,pass]
  ring

theorem three_value (t p : ℕ) (x : ℂ) :
    pass (p+1+1) (List.replicate p 1 ++ (List.replicate t 0 ++ [x,x,x])) =
      3*x^2-2*x^3 := by
  change gap 0 (p+1+1) _ = _
  rw [show p+1+1 = 2+p by omega,add_ones,add_zeroes]
  simp only [gap,pass]
  ring

theorem three_cube (t p a : ℕ) {x : ℂ} (h : inZ x) :
    board (p+t+3) a (List.replicate p 1 ++
      (List.replicate t 0 ++ [x,x,x])) := by
  left
  apply scalar
  · simp;omega
  intro z hz
  rcases List.mem_append.mp hz with hp|rest
  · exact .inr (.inl (List.mem_replicate.mp hp).2)
  rcases List.mem_append.mp rest with ht|end3
  · exact .inl (List.mem_replicate.mp ht).2
  have e : z = x := by simpa using end3
  rwa [e]

theorem terminal {s a q : ℕ} {N : ℝ}
    (big : 2 ≤ s) (width : 2*q+1 ≤ s) (mix : 1 ≤ q+a)
    (cap : ∀ ys zs, board s a ys → board s a zs →
      ‖pass (q+1) ys - pass (q+1) zs‖ ≤ 2*N) :
    2 ≤ N^2 := by
  cases q with
  | zero =>
    let t := s-2
    have h := cap _ _
      (.inr ⟨t,tip,by dsimp [t];omega,by omega,.inl rfl,rfl⟩)
      (.inr ⟨t,1-tip,by dsimp [t];omega,by omega,.inr rfl,rfl⟩)
    rw [switch_value,switch_value,sub_sub_cancel,
      show ∀ u v : ℂ, 1-u-(1-v) = v-u from by intros;ring] at h
    have x := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [gap_switch] at x
    nlinarith
  | succ p =>
    let t := s-(p+3)
    have e : s = p+t+3 := by dsimp [t];omega
    rw [e] at cap
    have h := cap _ _
      (three_cube t p a (x := tip) (.inr (.inr (.inl rfl))))
      (three_cube t p a (x := 1-tip) (.inr (.inr (.inr rfl))))
    rw [three_value,three_value] at h
    have x := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [gap_majority] at x
    nlinarith

end Direct.Fan
