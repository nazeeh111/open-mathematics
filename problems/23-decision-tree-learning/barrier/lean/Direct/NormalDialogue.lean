import Direct.Dialogue
import Direct.NormalForm

/-! A finite adaptive dialogue. The return polarity itself may depend
on the transcript. The cap need hold only on successful returns. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section

namespace Direct.Normal

inductive Program (n : ℕ) where
  | stop : Option (Form (Fin n)) → Program n
  | query : Point n → (Bool → Program n) → Program n

namespace Program

variable {n : ℕ}

def issue (f : Point n → Bool) : Program n → ℕ → List (Point n)
  | .stop _, _ => []
  | .query _ _, 0 => []
  | .query x next, b+1 => x :: issue f (next (f x)) b

def response (f : Point n → Bool) : Program n → ℕ → Option (Form (Fin n))
  | .stop t, _ => t
  | .query _ _, 0 => none
  | .query x next, b+1 => response f (next (f x)) b

theorem request_bound (f : Point n → Bool) (d : Program n) (b : ℕ) :
    (issue f d b).length ≤ b := by
  induction d generalizing b with
  | stop => simp [issue]
  | query x next ih =>
    cases b with
    | zero => simp [issue]
    | succ b => simpa only [issue,List.length_cons,Nat.succ_le_succ_iff] using ih (f x) b

/-- Equality only on the requests actually made suffices. In
particular no fresh randomness is used in replying to repeats. -/
theorem same_history (f g : Point n → Bool) (d : Program n) (b : ℕ)
    (agree : ∀ x ∈ issue f d b, f x = g x) :
    issue g d b = issue f d b ∧ response g d b = response f d b := by
  induction d generalizing b with
  | stop => simp [issue,response]
  | query x next ih =>
    cases b with
    | zero => simp [issue,response]
    | succ b =>
      have step := agree x (by simp [issue])
      have tail := ih (f x) b (fun y hy =>
        agree y (by rw [issue]; exact List.mem_cons.mpr (Or.inr hy)))
      simp only [issue,response,← step,tail.1,tail.2,and_self]

variable {A : Type} (P : A → Program n) (r : ℕ)

def truncate : (Point n → Bool) → A → Form (Fin n) := fun f a =>
  match response f (P a) (n^r) with
  | none => ⟨false,[]⟩
  | some t => if t.terms.length ≤ n^r then t else ⟨false,[]⟩

theorem bounded : ∀ f a, (truncate P r f a).terms.length ≤ n^r := by
  intro f a
  unfold truncate
  split
  · exact Nat.zero_le _
  split
  · assumption
  exact Nat.zero_le _

/-- The success event for the actual returned answer, before
defaulting to a constant. Nothing is asked of unsuccessful tapes
or of behavior away from balanced realizable oracles. -/
def qualifies [Fintype A] : Prop :=
  ∀ f : Point n → Bool,
    2 * (univ.filter fun x => f x = true).card = 2^n →
    (∃ h : Answer n, h.leaves ≤ n ∧ ∀ x, h.run x = f x) →
    2 * Fintype.card A ≤ 3 * (univ.filter fun a =>
      ∃ t : Form (Fin n), response f (P a) (n^r) = some t ∧
        t.terms.length ≤ n^r ∧ n * (mistakes t f).card ≤ 2^n).card

end Program
end Direct.Normal
