import Direct.Calibrate

/-! Finite adaptive interaction on a fixed tape. Query continuations
may depend on every earlier answer. Timeouts and malformed outputs
can be discarded even away from the learner's promise. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section

namespace Direct

abbrev Point (n : ℕ) := Input (Fin n)
abbrev Answer (n : ℕ) := UniformBarrier.Tree (Fin n)

/-- One coin tape gives an adaptive query strategy. A rejected or
malformed return is represented by none. -/
inductive Dialogue (n : ℕ) where
  | stop : Option (Answer n) → Dialogue n
  | query : Point n → (Bool → Dialogue n) → Dialogue n

namespace Dialogue

variable {n : ℕ}

def issue (f : Point n → Bool) : Dialogue n → ℕ → List (Point n)
  | .stop _, _ => []
  | .query _ _, 0 => []
  | .query x next, b+1 => x :: issue f (next (f x)) b

def response (f : Point n → Bool) : Dialogue n → ℕ → Option (Answer n)
  | .stop t, _ => t
  | .query _ _, 0 => none
  | .query x next, b+1 => response f (next (f x)) b

theorem request_bound (f : Point n → Bool) (d : Dialogue n) (b : ℕ) :
    (issue f d b).length ≤ b := by
  induction d generalizing b with
  | stop => simp [issue]
  | query x next ih =>
    cases b with
    | zero => simp [issue]
    | succ b => simpa only [issue,List.length_cons,Nat.succ_le_succ_iff] using ih (f x) b

/-- Equality only on the requests actually made suffices. In
particular no fresh randomness is used in replying to repeats. -/
theorem same_history (f g : Point n → Bool) (d : Dialogue n) (b : ℕ)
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

variable {A : Type} (P : A → Dialogue n) (r : ℕ)

/-- This strategy asks at most n^r questions and only passes trees
of at most n^r leaves to the assignment search. -/
def truncate : Learner n A := fun f a =>
  match response f (P a) (n^r) with
  | none => .leaf false
  | some t => if t.leaves ≤ n^r then t else .leaf false

theorem bounded (pos : 0 < n) : Capped (truncate P r) r := by
  intro f a
  have low : 1 ≤ n^r := Nat.pow_pos pos
  unfold truncate
  split
  · exact low
  split
  · assumption
  exact low

/-- The success event for the actual returned answer, before
defaulting to a constant. Nothing is asked of unsuccessful tapes
or of behavior away from balanced realizable oracles. -/
def qualifies [Fintype A] : Prop :=
  ∀ f : Point n → Bool,
    2 * (univ.filter fun x => f x = true).card = 2^n →
    (∃ h : Answer n, h.leaves ≤ n ∧ ∀ x, h.run x = f x) →
    2 * Fintype.card A ≤ 3 * (univ.filter fun a =>
      ∃ t : Answer n, response f (P a) (n^r) = some t ∧
        t.leaves ≤ n^r ∧ n * errors f t ≤ 2^n).card

theorem retained [Fintype A] (ok : qualifies P r) : Learns (truncate P r) := by
  intro f balanced small
  refine (ok f balanced small).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro a ha
  obtain ⟨t,success,short,acc⟩ := (mem_filter.mp ha).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simpa only [truncate,success,if_pos short] using acc

end Dialogue

namespace Parameters

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1500000

variable {s : Parameters} {m c r v b : ℕ} {E : s.Vectors m}
    {cs : Fin c → Clause (Fin m)}

/-- The very same public oracle is run on both learner tapes.
A successful output is checked even when the target is not small. -/
def Interactive (E : s.Vectors m) (cs : Fin c → Clause (Fin m)) (r v b : ℕ) : Prop :=
  Nonempty (Protocol E cs) ∧ ∀ π : Protocol E cs, ∀ k : ℕ,
    Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
    ∀ e : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
      ∀ P : Fin (2^k) → Dialogue s.n,
        (∀ z x, π.run (Dialogue.truncate P r) (e z) = some x → ∀ i, Sat (cs i) x) ∧
        (Dialogue.qualifies P r → (∃ x, ∀ i, Sat (cs i) x) →
          22 * Fintype.card (s.SeedSpace v b k) ≤
            27 * count (fun z => (π.run (Dialogue.truncate P r) (e z)).isSome))

theorem interactive_of_works (h : Works E cs r v b) (pos : 0 < s.n) :
    Interactive E cs r v b := by
  refine ⟨h.1,fun π k => ?_⟩
  have transfer := (h.2 π).2.2.2 k
  refine ⟨transfer.1,fun e P => ?_⟩
  have guarantee := transfer.2 e (Dialogue.truncate P r)
  exact ⟨guarantee.1,fun good =>
    guarantee.2 (Dialogue.retained P r good) (Dialogue.bounded P r pos)⟩

end Parameters
end Direct
