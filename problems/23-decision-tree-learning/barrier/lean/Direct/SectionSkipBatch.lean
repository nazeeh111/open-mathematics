import Direct.SectionSkipMean

/-!
# Real batches of ordinary binary questions

A batch fixes a set of fresh positions. Its continuations can depend on
all the replies. A stage with an empty batch costs no binary depth. The
loss bound below averages over all the replies without assuming a bound
for any individual reply on the error of the simulated prediction.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Pivot Repetition.Prune

variable {I : Type} [DecidableEq I] {F : Face I} {S : Finset I} {i : I}
    {u : DT I} {b q d : ℕ}

/-- Record the actual or virtual replies on a set of positions. -/
def assign (F : Face I) (S : Finset I) (w : Input I) : Face I :=
  fun j => if j ∈ S then some (w j) else F j

theorem assign_empty (F : Face I) (w : Input I) : assign F ∅ w = F := by
  funext i
  simp [assign]

theorem assign_pin (hi : i ∉ S) (F : Face I) (v : Bool) (w : Input I) :
    assign (pin F i v) S w = assign F (insert i S) (endpoint i v w) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [assign, hi, endpoint, pin]
  simp [assign, pin, h, endpoint]

theorem assign_under (free : ∀ i ∈ S, F i = none) (w : Input I) :
    Under F (assign F S w) := by
  intro j v a
  have out : j ∉ S := fun h => Option.noConfusion ((free j h).symm.trans a)
  simpa [assign, out] using a

/-- The whole batch precedes any continuation satisfying P. -/
inductive ReadBatch (P : Face I → DT I → Prop) : Face I → Finset I → DT I → Prop
  | done {F u} (next : P F u) : ReadBatch P F ∅ u
  | ask {F i S l r} (free : F i = none) (new : i ∉ S)
      (lo : ReadBatch P (pin F i false) S l)
      (hi : ReadBatch P (pin F i true) S r) :
      ReadBatch P F (insert i S) (.ask i l r)

/-- A tree obtained using at most q batches from the given choices,
with at most b questions in each. -/
def Staged (allowed : Face I → Finset I → Prop) (b : ℕ) : ℕ → Face I → DT I → Prop
  | 0, _, u => ∃ v, u = .leaf v
  | q+1, F, u => (∃ v, u = .leaf v) ∨
      ∃ S, allowed F S ∧ S.card ≤ b ∧ ReadBatch (Staged allowed b q) F S u

variable {allowed : Face I → Finset I → Prop} {P : Face I → DT I → Prop}

theorem Staged.leaf (v : Bool) : Staged allowed b q F (.leaf v) := by
  cases q
  · exact ⟨v, rfl⟩
  · exact Or.inl ⟨v, rfl⟩

theorem ReadBatch.bounds (read : ReadBatch P F S u)
    (tail : ∀ {A v}, P A v → Fresh v A ∧ depth v ≤ d) :
    Fresh u F ∧ depth u ≤ d + S.card := by
  induction read with
  | done next => simpa using tail next
  | ask free new _ _ l r =>
    refine ⟨⟨free, l.1, r.1⟩, ?_⟩
    rw [depth, card_insert_of_not_mem new, ← Nat.add_assoc]
    exact Nat.succ_le_succ (max_le l.2 r.2)

theorem Staged.bounds (h : Staged allowed b q F u) : Fresh u F ∧ depth u ≤ q*b := by
  induction q generalizing F u with
  | zero =>
    obtain ⟨v, rfl⟩ := h
    exact ⟨True.intro, Nat.zero_le _⟩
  | succ q ih =>
    rcases h with ⟨v, rfl⟩ | ⟨S, _, small, read⟩
    · exact ⟨True.intro, Nat.zero_le _⟩
    obtain ⟨fr, dep⟩ := read.bounds (d := q*b) (fun h => ih h)
    rw [Nat.succ_mul]
    exact ⟨fr, dep.trans (Nat.add_le_add_left small _)⟩

theorem Staged.size (h : Staged allowed b q F u) : u.leaves ≤ 2^(q*b) :=
  (leaves_depth u).trans (Nat.pow_le_pow_right (by decide) h.bounds.2)

variable [Fintype I]

/-- Assemble actual subtrees. Both the existing error and the additional
allowance have coefficient one, regardless of the batch size. -/
theorem assemble (f T : Input I → Bool) (δ : ℚ) (free : ∀ i ∈ S, F i = none)
    (children : ∀ w, ∃ v, P (assign F S w) v ∧
      error f (assign F S w) v ≤ loss f (assign F S w) T + δ) :
    ∃ u, ReadBatch P F S u ∧ error f F u ≤ loss f F T + δ := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨v, h, cost⟩ := children (fun _ => false)
    rw [assign_empty] at h cost
    exact ⟨v, .done h, cost⟩
  | @insert i S hi ih =>
    have a := free i (mem_insert_self _ _)
    have branch (v : Bool) : ∃ u, ReadBatch P (pin F i v) S u ∧
        error f (pin F i v) u ≤ loss f (pin F i v) T + δ := by
      apply ih
      · intro j hj
        have ne : j ≠ i := by rintro rfl; exact hi hj
        simpa [pin, ne] using free j (mem_insert_of_mem hj)
      intro w
      rw [assign_pin hi]
      exact children _
    obtain ⟨l, left, lo⟩ := branch false
    obtain ⟨r, right, up⟩ := branch true
    refine ⟨.ask i l r, .ask a hi left right, ?_⟩
    linarith only [lo, up, error_ask f a l r, loss_split f T a]

end Direct.Section.Skip
