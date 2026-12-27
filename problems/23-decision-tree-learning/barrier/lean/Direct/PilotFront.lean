import Direct.PilotTrace

/-! Partial simulations can resume, and distinguishing simulations must progress. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Test

variable {X : Type} [DecidableEq X]

/-- The affordable front up to, but excluding, the first unknown control. -/
def front (K : X → Bool) : Test X → (X → Bool) → Finset X
  | .stop _, _ => ∅
  | .ask i _ u, x => if K i then insert i (front K (u (x i)) x) else ∅

def paid (C K : X → Bool) : Test X → (X → Bool) → ℕ
  | .stop _, _ => 0
  | .ask i b u, x => if K i then
    (if C i = true ∧ x i ≠ b then 1 else 0) + paid C K (u (x i)) x
    else 0

def query (K : X → Bool) : Test X → (X → Bool) → Option X
  | .stop _, _ => none
  | .ask i _ u, x => if K i then query K (u (x i)) x else some i

variable {C K x y : X → Bool} {t : Test X}

theorem extend (h : ∀ j ∈ t.front K x, x j = y j) :
    t.front K x ⊆ t.seen y ∧ t.paid C K x ≤ t.toll C y := by
  induction t with
  | stop b => simp [front,seen,paid,toll]
  | ask i b u ih =>
    rw [front] at h ⊢
    rw [seen,paid,toll]
    cases k : K i with
    | false => simp
    | true =>
      simp only [k,↓reduceIte] at h ⊢
      have e := h i (mem_insert_self ..)
      obtain ⟨s,l⟩ := ih (x i) (fun j hj => h j (mem_insert_of_mem hj))
      rw [← e]
      exact ⟨insert_subset_insert i s,Nat.add_le_add_left l _⟩

theorem known (K : X → Bool) (t : Test X) (x : X → Bool) :
    ∀ j ∈ t.front K x, K j = true := by
  induction t with
  | stop b => simp [front]
  | ask i b u ih =>
    cases k : K i with
    | false => simp [front,k]
    | true =>
      rw [front,if_pos k]
      exact (forall_mem_insert _ _ _).mpr ⟨k,ih (x i)⟩

omit [DecidableEq X] in
theorem locked (h : t.query K x = none) (e : ∀ j, K j = true → x j = y j) :
    t.run x = t.run y := by
  induction t with
  | stop b => rfl
  | ask i b u ih =>
    cases k : K i with
    | false => simp [query,k] at h
    | true =>
      rw [query,if_pos k] at h
      rw [run,run,← e i k]
      exact ih (x i) h

omit [DecidableEq X] in
theorem progress {z : X → Bool} (left : ∀ j, K j = true → x j = y j)
    (right : ∀ j, K j = true → x j = z j) (diff : t.run y ≠ t.run z) :
    ∃ i, t.query K x = some i ∧ K i = false := by
  cases h : t.query K x with
  | none => exact (diff ((locked h left).symm.trans (locked h right))).elim
  | some i =>
    refine ⟨i,rfl,?_⟩
    clear diff
    induction t with
    | stop b => simp [query] at h
    | ask j b u ih =>
      cases k : K j with
      | false =>
        simp [query,k] at h
        exact h ▸ k
      | true =>
        rw [query,if_pos k] at h
        exact ih (x j) h

end Test

end Direct.Pilot
