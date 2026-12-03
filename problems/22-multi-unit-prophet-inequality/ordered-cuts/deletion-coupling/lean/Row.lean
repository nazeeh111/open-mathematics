import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Prophet58.DeletionCoupling

noncomputable def greedy (short long : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | b + 1 => max 0 (greedy short long b + short b - long b)

/-- An admissible split keeps the before-deletion and after-deletion masses
and the deleted mass nonnegative, and matches both prescribed rows. -/
def Split (short long P K H : ℕ → ℝ) (R : ℕ) : Prop :=
  P 0 = 0 ∧ P R = 0 ∧ (∀ b ≤ R, 0 ≤ P b) ∧
    ∀ b < R, 0 ≤ K b ∧ 0 ≤ H b ∧
      short b = K b + P (b + 1) ∧ long b = K b + P b + H b

theorem greedy_nonnegative (short long : ℕ → ℝ) (b : ℕ) :
    0 ≤ greedy short long b := by
  cases b with
  | zero => simp [greedy]
  | succ b => exact le_max_left _ _

theorem greedy_minimal {short long P K H : ℕ → ℝ} {R : ℕ}
    (hs : Split short long P K H R) (b : ℕ) (hb : b ≤ R) :
    greedy short long b ≤ P b := by
  obtain ⟨hzero, _, hp, hm⟩ := hs
  induction b with
  | zero => simp [greedy, hzero]
  | succ b ih =>
    have hlt : b < R := Nat.lt_of_succ_le hb
    have hv := ih hlt.le
    obtain ⟨_, hH, hshort, hlong⟩ := hm b hlt
    rw [greedy]
    exact max_le (hp (b + 1) hb) (by linarith)

theorem greedy_box_necessary {short long P K H : ℕ → ℝ} {R : ℕ}
    (hs : Split short long P K H R) :
    ∀ b < R, greedy short long (b + 1) ≤ short b := by
  intro b hb
  have hmin := greedy_minimal hs (b + 1) (Nat.succ_le_of_lt hb)
  obtain ⟨_, _, _, hm⟩ := hs
  obtain ⟨hK, _, hshort, _⟩ := hm b hb
  linarith

theorem greedy_constructs_split (short long : ℕ → ℝ) (R : ℕ)
    (hfinal : R ≠ 0 → short (R - 1) = 0)
    (hbox : ∀ b < R, greedy short long (b + 1) ≤ short b) :
    Split short long (greedy short long)
      (fun b => short b - greedy short long (b + 1))
      (fun b => long b - short b - greedy short long b + greedy short long (b + 1)) R := by
  refine ⟨rfl, ?_, fun b _ => greedy_nonnegative short long b, ?_⟩
  · cases R with
    | zero => rfl
    | succ r =>
      have hz := hfinal (Nat.succ_ne_zero r)
      have hu := hbox r (Nat.lt_succ_self r)
      rw [Nat.succ_sub_one] at hz
      exact le_antisymm (hu.trans_eq hz) (greedy_nonnegative short long (r + 1))
  · intro b hb
    have hh : greedy short long b + short b - long b ≤ greedy short long (b + 1) := by
      rw [greedy]
      exact le_max_right _ _
    dsimp
    exact ⟨sub_nonneg.mpr (hbox b hb), by linarith, by linarith, by linarith⟩

#print axioms greedy_minimal
#print axioms greedy_box_necessary
#print axioms greedy_constructs_split

end Prophet58.DeletionCoupling
