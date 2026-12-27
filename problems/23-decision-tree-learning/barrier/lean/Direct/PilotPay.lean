import Direct.PilotFork

/-! The two continuations used to pay for a pair of data inputs. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Test

variable {X : Type} [DecidableEq X]
    {t : Test X} {C K x y z w : X → Bool} {i j : X}

theorem pair_sub {A : Finset X} (p : i ∈ A) (q : j ∈ A) : ({i,j} : Finset X) ⊆ A := by
  intro k m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · exact p
  exact q

def earns (t : Test X) (C K x : X → Bool) (S : Finset X) : Prop :=
  ∃ z, (∀ k ∈ t.front K x, x k = z k) ∧ S ⊆ t.seen z ∧
    t.paid C K x ≤ t.toll C z

theorem same (a : ∀ k, K k = true → x k = z k)
    {S : Finset X} (p : ∀ i ∈ S, t.pivot z i) : t.earns C K x S := by
  have h : ∀ k ∈ t.front K x, x k = z k := fun k g => a k (known K t x k g)
  exact ⟨z,h,fun i m => paid_for (p i m),(extend (C := C) h).2⟩

theorem unsent (a : ∀ k, K k = true → k ≠ i → x k = z k)
    (h : i ∉ t.front K x) (p : t.pivot z i) (q : t.pivot z j) :
    t.earns C K x {i,j} := by
  have e := replay a h
  exact ⟨z,e,pair_sub (paid_for p) (paid_for q),
    (extend (C := C) e).2⟩

theorem both (p : i ∈ t.front K x) (q : j ∈ t.front K x) :
    t.earns C K x {i,j} := by
  have e : ∀ k ∈ t.front K x, x k = x k := fun _ _ => rfl
  obtain ⟨s,b⟩ := extend (C := C) e
  exact ⟨x,e,pair_sub (s p) (s q),b⟩

/-- Two adjacent fake words allow either an AND or the dual OR.
The two moving bits need not be expensive. -/
theorem corners (d : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (a : ∀ k, K k = true → k ≠ i → x k = z k)
    (b : ∀ k, K k = true → k ≠ j → y k = z k)
    (p : t.pivot z i) (q : t.pivot z j) :
    t.earns C K x {i,j} ∨ t.earns C K y {i,j} := by
  by_cases m : i ∈ t.front K x
  · by_cases n : j ∈ t.front K y
    · exact (fork d m n).imp (both m) (fun h => both h n)
    right
    rw [pair_comm]
    exact unsent b n q p
  exact Or.inl (unsent a m p q)

/-- One mixed word between two nonconstant endpoints. -/
theorem mixed (a : ∀ k, K k = true → k ≠ i → x k = z k)
    (b : ∀ k, K k = true → x k = w k)
    (p : t.pivot z i) (q : t.pivot z j) (r : t.pivot w j) :
    t.earns C K x {i,j} := by
  by_cases h : i ∈ t.front K x
  · have e : ∀ k ∈ t.front K x, x k = w k := fun k g => b k (known K t x k g)
    obtain ⟨s,toll_le⟩ := extend (C := C) e
    exact ⟨w,e,pair_sub (s h) (paid_for r),toll_le⟩
  exact unsent a h p q

end Test

end Direct.Pilot
