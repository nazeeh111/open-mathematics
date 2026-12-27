import Direct.CutObstruct

/-! Assembling independent terminal trees on all assignments of a group. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]
  {S P : Finset I} {C : Set (Word I)} {f : Word I → Bool} {i : I}
  {u v : Budget.Tree I} {r d q : ℕ}

/-- q times the conditional error is at most two. This includes the
constant for the dyadic bound in the rank theorem. -/
def good (f : Word I → Bool) (q r d : ℕ) (S : Finset I)
    (C : Set (Word I)) (u : Budget.Tree I) : Prop :=
  u.fresh ∧ u.only (· ∈ S) ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ d ∧
  q * err f u.read C ≤ 2 * mass C

def possible (f : Word I → Bool) (q r d : ℕ)
    (S : Finset I) (C : Set (Word I)) := ∃ u, good f q r d S C u

theorem glue_tree (m : i ∈ S)
    (a : good f q r d (S.erase i) (face C i false) u)
    (b : good f q r d (S.erase i) (face C i true) v) :
    good f q (r+1) (d+1) S C (.ask i u v) := by
  rcases a with ⟨fu,su,ru,du,eu⟩
  rcases b with ⟨fv,sv,rv,dv,ev⟩
  obtain ⟨ul,un⟩ := uses_subset su
  obtain ⟨vl,vn⟩ := uses_subset sv
  refine ⟨⟨fu,fv,un,vn⟩,⟨m,ul,vl⟩,?_,?_,?_⟩
  · rw [Budget.Tree.rank,combine]
    split <;> omega
  · rw [Budget.Tree.depth]
    omega
  · have h := Nat.mul_le_mul_left q (err_next f C i false u v)
    rw [Nat.mul_add] at h
    apply (h.trans (Nat.add_le_add eu ev)).trans
    rw [← Nat.mul_add]
    exact le_of_eq (congrArg (2 * ·) (partition C i false))

theorem glue (m : i ∈ S)
    (a : ∀ b, possible f q r d (S.erase i) (face C i b)) :
    possible f q (r+1) (d+1) S C := by
  obtain ⟨l,hl⟩ := a false
  obtain ⟨h,hh⟩ := a true
  exact ⟨_,glue_tree m hl hh⟩

theorem glue_group (small : P ⊆ S)
    (cells : ∀ x, possible f q r d (S \ P) (fixOn C P x)) :
    possible f q (r+P.card) (d+P.card) S C := by
  induction P using Finset.induction_on generalizing S C with
  | empty =>
    simpa using cells (fun _ => false)
  | @insert j P hj ih =>
    rw [card_insert_of_not_mem hj,← Nat.add_assoc,← Nat.add_assoc]
    apply glue (small (mem_insert_self ..))
    intro b
    apply ih
    · intro i m
      exact mem_erase.mpr ⟨fun e => hj (e ▸ m),small (mem_insert_of_mem m)⟩
    · intro x
      have e : S \ insert j P = S.erase j \ P := by
        ext k
        by_cases m : k = j
        · subst k; simp
        · simp [m]
      rw [← add_pin hj, ← e]
      exact cells _

/-- At an accepted terminal soundness needs no rank promise on the target.
The budget r is a bound on the returned tree. -/
theorem accepted {A : Rules I} {e : ℕ} (s : search A d S C r = some u)
    (flatness : flat S C) (valid : honest A f e d S C)
    (boundary : q*profile d r ≤ 2^d) (early : 2^d*e ≤ mass C) : good f q r d S C u := by
  obtain ⟨fr,uses,rank,depth⟩ := shape (trace s)
  refine ⟨fr,uses,rank,depth,?_⟩
  have h := loss (trace s) flatness valid
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d from by positivity)
  calc
    _ = q * (2^d * err f u.read C) := by ring
    _ ≤ q * (profile d r * (2^d*e + mass C)) := Nat.mul_le_mul_left _ h
    _ = q * profile d r * (2^d*e + mass C) := by ring
    _ ≤ 2^d * (mass C + mass C) :=
      Nat.mul_le_mul boundary (Nat.add_le_add_right early _)
    _ = _ := by ring

end Direct.Cut
