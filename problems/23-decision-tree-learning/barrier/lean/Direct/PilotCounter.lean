import Direct.PilotBranch

/-! Balancing the errors over the fake words in one interval. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {A : Finset I} {f : I → ℕ} {i : I} {b d : ℕ}

def balanced (A : Finset I) (f : I → ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, f i ≤ f j + 1

def tick (f : I → ℕ) (i : I) (b : ℕ) := fun j => if j = i then f j + b else f j

omit [DecidableEq I] in
theorem reset (A : Finset I) : balanced A (fun _ => 0) := by
  intro i _ j _
  exact Nat.zero_le _

theorem stays (h : balanced A f) (cheap : ∀ j ∈ A, f i ≤ f j)
    (one : b ≤ 1) : balanced A (tick f i b) := by
  intro j hj k hk
  have l : f k ≤ tick f i b k := by unfold tick; split <;> omega
  have r : tick f i b j ≤ f k+1 := by
    by_cases e : j = i
    · subst j
      simpa [tick] using Nat.add_le_add (cheap k hk) one
    simpa [tick,e] using h j hj k hk
  exact r.trans (Nat.succ_le_succ l)

theorem increments (a : i ∈ A) :
    (∑ j ∈ A, tick f i b j) = (∑ j ∈ A, f j) + b := by
  have e : ∀ j, tick f i b j = f j + if j = i then b else 0 := by
    intro j
    by_cases u : j = i <;> simp [tick,u]
  simp only [e,sum_add_distrib]
  simp [a]

/-- The best simulation just before the last probe pays for the phase. -/
theorem closing {l : I} (u : l ∈ A) (small : f l ≤ d)
    (bnd : balanced A f) (a : i ∈ A)
    (cheap : ∀ j ∈ A, f i ≤ f j) (one : b ≤ 1) :
    (∑ j ∈ A, f j) + b ≤ A.card*(d+1) := by
  rw [← increments a]
  calc
    _ ≤ ∑ _j ∈ A, (d+1) := by
      apply sum_le_sum
      intro j hj
      by_cases e : j = i
      · subst j
        simpa [tick] using Nat.add_le_add ((cheap l u).trans small) one
      simpa [tick,e] using (bnd j hj l u).trans (Nat.succ_le_succ small)
    _ = _ := by simp

end Direct.Pilot
