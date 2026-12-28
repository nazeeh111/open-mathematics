import Direct.CutChoice

/-! The search writes an ordinary tree with control on all statistically accepted leaves. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I]

/-- A trace includes every opportunity to stop, with an actual leaf on
either kind of stop. The first and second arms can have either order. -/
inductive Run (A : Rules I) :
    ℕ → Finset I → Set (Word I) → ℕ → Budget.Tree I → Prop
  | edge (r S C b) : Run A 0 S C r (.leaf b)
  | early {r d S C b} (e : A C = some b) : Run A (d+1) S C r (.leaf b)
  | split {r d S C i b u w} (pos : 0 < r) (m : i ∈ S)
      (lo : Run A d (S.erase i) (face C i b) (r-1) u)
      (hi : Run A d (S.erase i) (face C i (!b)) r w) :
      Run A (d+1) S C r (attach i b u w)

variable {S : Finset I} {C : Set (Word I)} {A : Rules I}
  {r d : ℕ} {t : Budget.Tree I}

theorem trace (e : search A d S C r = some t) :
    Run A d S C r t := by
  induction d generalizing S C r t with
  | zero =>
    rw [search] at e
    cases e
    exact .edge ..
  | succ d ih =>
    rw [search] at e
    cases a : A C with
    | some v =>
      rw [a] at e
      cases e
      exact .early a
    | none =>
      by_cases h : r = 0
      · simp [a,h] at e
      simp only [a,if_neg h] at e
      obtain ⟨i,m,b,u,w,l,z,rfl⟩ := step_parts e
      exact .split (Nat.pos_of_ne_zero h) m (ih l) (ih z)

theorem rank_join {x y r : ℕ} (p : 0 < r) (h : x ≤ r-1) (g : y ≤ r) :
    combine x y ≤ r ∧ combine y x ≤ r := by
  unfold combine
  split_ifs <;> omega

theorem uses_subset {u : Budget.Tree I} {i : I} (h : u.only (· ∈ S.erase i)) :
    u.only (· ∈ S) ∧ u.only (· ≠ i) := by
  exact ⟨u.only_mono h fun _ m => (mem_erase.mp m).2,
    u.only_mono h fun _ m => (mem_erase.mp m).1⟩

theorem shape (p : Run A d S C r t) :
    t.fresh ∧ t.only (· ∈ S) ∧ t.rank ≤ r ∧ t.depth (fun _ => 1) ≤ d := by
  induction p with
  | edge | early => simp [Budget.Tree.fresh,Budget.Tree.only,Budget.Tree.rank,Budget.Tree.depth]
  | @split r d S C i b u w pos m _ _ lo hi =>
    have l := uses_subset lo.2.1
    have h := uses_subset hi.2.1
    have c := rank_join pos lo.2.2.1 hi.2.2.1
    have x := lo.2.2.2
    have y := hi.2.2.2
    cases b
    · refine ⟨⟨lo.1,hi.1,l.2,h.2⟩,⟨m,l.1,h.1⟩,c.1,?_⟩
      simp [attach,Budget.Tree.depth]
      omega
    · refine ⟨⟨hi.1,lo.1,h.2,l.2⟩,⟨m,h.1,l.1⟩,c.2,?_⟩
      simp [attach,Budget.Tree.depth]
      omega

/-- Failure and success together. -/
theorem build {f : Word I → Bool} (a : ready A f d S C) (b : fits S C f r) :
    ∃ u : Budget.Tree I, search A d S C r = some u ∧ u.fresh ∧
      u.only (· ∈ S) ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ d := by
  obtain ⟨u,e⟩ := found a b
  exact ⟨u,e,shape (trace e)⟩

end Direct.Cut
