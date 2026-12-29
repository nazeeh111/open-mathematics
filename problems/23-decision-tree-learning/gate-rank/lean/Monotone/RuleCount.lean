import Monotone.RuleSupport
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Counting named rules through disjoint outcomes of a restriction experiment.
The event weights below need not be uniform. The activation algorithm
bounds individual event weights separately.
-/
namespace CubeTree.Rule
open Finset
variable {I : Type} [DecidableEq I]

/-- A test on two opposite corners suffices for every assignment of
the free exterior. The remaining raw inputs are ordered coordinatewise. -/
theorem force {f g : Word I → Prop} {D : Finset I} {a b x : Word I}
    (mono : ∀ u v : Word I, (∀ i, u i ≤ v i) → f u → f v)
    (lo : Matches f g D a) (hi : Matches f g D b)
    (inside : ∀ i ∉ D, a i ≤ x i ∧ x i ≤ b i) :
    Matches f g D x := by
  intro z
  have lower : ∀ i, write D a z i ≤ write D x z i := by
    intro i
    by_cases d : i ∈ D
    · simp [write, d]
    simpa [write,d] using (inside i d).1
  have upper : ∀ i, write D x z i ≤ write D b z i := by
    intro i
    by_cases d : i ∈ D
    · simp [write, d]
    simpa [write,d] using (inside i d).2
  exact ⟨fun h => (hi z).mp (mono _ _ upper h),
         fun h => mono _ _ lower ((lo z).mpr h)⟩

omit [DecidableEq I] in
/-- If two named outcomes describe one function on the full cube,
each live coordinate of one rule must be in the other's data set. -/
theorem retained {D E : Finset I} {g h : Word I → Prop}
    (live : ∀ i ∈ D, Live g i)
    (determined : ∀ x y, Agree E x y → h x → h y)
    (same : ∀ x, g x ↔ h x) : D ⊆ E := by
  intro i hi
  obtain ⟨x,y,e,yes,no⟩ := live i hi
  by_contra off
  have agree : Agree E x y := fun j hj => e j (fun eq => off (eq ▸ hj))
  exact no ((same y).mpr (determined _ _ agree ((same x).mp yes)))

/-- Each elementary draw is charged to at most one named rule. -/
theorem events {A B : Type} (rules : Finset A) (draws : Finset B)
    (p : B → ℕ) (win : A → B → Prop)
    [dec : ∀ i j, Decidable (win i j)]
    (disjoint : ∀ i ∈ rules, ∀ k ∈ rules, ∀ j ∈ draws, win i j → win k j → i=k)
    (q : ℕ) (each : ∀ i ∈ rules, q ≤ ∑ j ∈ draws, if win i j then p j else 0) :
    rules.card*q ≤ ∑ j ∈ draws, p j := by
  classical
  calc
    _ = ∑ _i ∈ rules, q := by simp
    _ ≤ ∑ i ∈ rules, ∑ j ∈ draws, if win i j then p j else 0 := sum_le_sum each
    _ = ∑ j ∈ draws, ∑ i ∈ rules, if win i j then p j else 0 := sum_comm
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro j hj
      by_cases yes : ∃ i ∈ rules, win i j
      · obtain ⟨i,hi,hw⟩ := yes
        rw [sum_eq_single_of_mem i hi]
        · exact le_of_eq (if_pos hw)
        intro k hk ne
        exact if_neg (fun wk => ne (disjoint k hk i hi j hj wk hw))
      · push_neg at yes
        have empty : ∀ i ∈ rules, (if win i j then p j else 0) = 0 :=
          fun i hi => if_neg (yes i hi)
        rw [sum_eq_zero empty]
        exact Nat.zero_le _

end CubeTree.Rule

namespace CubeTree.SearchCount

/-- Extend a history by one unit. Its weight includes each possible
answer word as well as the choice of the rule. -/
def prior (N : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * (N n + prior N b n)

theorem histories {N : ℕ → ℕ} {b : ℕ} (root : N 0 ≤ 1)
    (branches : ∀ n, N (n+1) ≤ prior N b (n+1)) (p : ℕ) :
    N p + prior N b p ≤ (2*b)^p := by
  induction p with
  | zero => simpa [prior] using root
  | succ p ih =>
    have a := branches p
    rw [prior] at a ⊢
    rw [pow_succ]
    nlinarith only [a, Nat.mul_le_mul_left b ih]

/-- A fresh copy for every group answer fits the depth budget. -/
theorem copies {w c p b n : ℕ} (charge : b ≤ c) (fits : c ≤ p)
    (one : n ≤ 2^(w+(p-c))) : 2^b * n ≤ 2^(w+p) := by
  calc
    _ ≤ 2^b * 2^(w+(p-c)) := Nat.mul_le_mul_left _ one
    _ = 2^(b+(w+(p-c))) := (pow_add _ _ _).symm
    _ ≤ 2^(w+p) := Nat.pow_le_pow_right (by decide) (by omega)

end CubeTree.SearchCount
