import Monotone.Defer
import Monotone.Ranked
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Mixed differences on a data face. Terms from paths omitting any
requested coordinate cancel at each fixed choice of the controls. -/
namespace CubeTree.Survey
open Finset Defer

variable {C D : Type} [DecidableEq D]

def readSet (x : C → Bool) (y : D → Bool) : Program C D → Finset D
  | .leaf _ => ∅
  | .ask (.inl (i,_)) l r => side (readSet x y l) (readSet x y r) (x i)
  | .ask (.inr j) l r => insert j (side (readSet x y l) (readSet x y r) (y j))

def change (i : D) (y : D → Bool) : D → Bool :=
  fun j => if j = i then !(y j) else y j

theorem twice (i : D) (y : D → Bool) : change i (change i y) = y := by
  funext j
  by_cases h : j = i <;> simp [change, h]

theorem avoid (x : C → Bool) (y : D → Bool) (i : D) (t : Program C D)
    (skip : i ∉ readSet x y t) :
    readSet x (change i y) t = readSet x y t ∧
      t.eval (input x (change i y)) = t.eval (input x y) := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask a l r hl hr =>
    rcases a with ⟨j,b⟩|j
    · cases e : x j <;> simp [readSet,Tree.eval,input,side,e] at skip ⊢
      · exact hl skip
      · exact hr skip
    · have ne : j ≠ i := by
        intro eq
        subst j
        exact skip (mem_insert_self _ _)
      have same : change i y j = y j := by simp [change,ne]
      cases e : y j
      · simp [readSet,side,e] at skip
        obtain ⟨set,ans⟩ := hl skip.2
        simp [readSet,Tree.eval,input,side,same,e,set,ans]
      · simp [readSet,side,e] at skip
        obtain ⟨set,ans⟩ := hr skip.2
        simp [readSet,Tree.eval,input,side,same,e,set,ans]

/-- The omitted coordinate is a function of the observed set alone. -/
noncomputable def mate (H M : Finset D) (y : D → Bool) :=
  if h : H ⊆ M then y else change (Classical.choose (not_subset.mp h)) y

theorem pair_step (x : C → Bool) (t : Program C D) (H : Finset D)
    (F : Finset (D → Bool)) (sign : (D → Bool) → ℤ)
    (face : ∀ y ∈ F, ∀ i ∈ H, change i y ∈ F)
    (neg : ∀ y ∈ F, ∀ i ∈ H, sign (change i y) = -sign y)
    (y : D → Bool) (hy : y ∈ F) :
    let z := mate H (readSet x y t) y
    z ∈ F ∧ mate H (readSet x z t) z = y ∧
      (if H ⊆ readSet x z t then 0 else if t.eval (input x z) then sign z else 0) =
      -(if H ⊆ readSet x y t then 0 else if t.eval (input x y) then sign y else 0) := by
  by_cases done : H ⊆ readSet x y t
  · simp [mate,done,hy]
  let i := Classical.choose (not_subset.mp done)
  have ok : i ∈ H ∧ i ∉ readSet x y t := Classical.choose_spec (not_subset.mp done)
  obtain ⟨set,ans⟩ := avoid x y i t ok.2
  have step : mate H (readSet x y t) y = change i y := dif_neg done
  dsimp only
  rw [step, set, ans]
  refine ⟨face y hy i ok.1,?_,?_⟩
  · rw [mate, dif_neg done]
    exact twice i y
  · rw [if_neg done, if_neg done, neg y hy i ok.1]
    cases t.eval (input x y) <;> simp

theorem cancellation (x : C → Bool) (t : Program C D) (H : Finset D)
    (F : Finset (D → Bool)) (sign : (D → Bool) → ℤ)
    (face : ∀ y ∈ F, ∀ i ∈ H, change i y ∈ F)
    (neg : ∀ y ∈ F, ∀ i ∈ H, sign (change i y) = -sign y) :
    (∑ y ∈ F, if t.eval (input x y) then sign y else 0) =
    ∑ y ∈ F, if H ⊆ readSet x y t then
      (if t.eval (input x y) then sign y else 0) else 0 := by
  let m := fun y => mate H (readSet x y t) y
  let lost := fun y => if H ⊆ readSet x y t then 0 else
    (if t.eval (input x y) then sign y else 0)
  have ok (y) (hy : y ∈ F) : m y ∈ F ∧ m (m y) = y ∧ lost (m y) = -lost y :=
    pair_step x t H F sign face neg y hy
  have eq : (∑ y ∈ F, -lost y) = ∑ y ∈ F, lost y := by
    refine sum_bij (fun y _ => m y) (fun y hy => (ok y hy).1) ?_ ?_
      (fun y hy => (ok y hy).2.2.symm)
    · intro y hy z hz same
      exact (ok y hy).2.1.symm.trans ((congrArg m same).trans (ok z hz).2.1)
    · intro y hy
      exact ⟨m y,(ok y hy).1,(ok y hy).2.1⟩
  rw [sum_neg_distrib] at eq
  have zero : (∑ y ∈ F, lost y) = 0 := by omega
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ zero
  apply sum_congr rfl
  intro y _
  by_cases h : H ⊆ readSet x y t <;> simp [lost,h]

theorem read_cost (x : C → Bool) (y : D → Bool) (t : Program C D)
    (w : D → ℕ) (pos : ∀ i, 0 < w i) :
    Reserve.cost w (readSet x y t) ≤ charge w x y t := by
  unfold Reserve.cost
  induction t with
  | leaf => simp [readSet,charge]
  | ask a l r hl hr =>
    rcases a with ⟨j,b⟩|j
    · cases e : x j <;> simp only [charge,readSet,side,e] <;> simp_all
    · have step (A : Finset D) (k : ℕ) (bound : (∏ i ∈ A, w i) ≤ k) :
          (∏ i ∈ insert j A, w i) ≤ w j * k := by
        by_cases seen : j ∈ A
        · rw [insert_eq_of_mem seen]
          exact bound.trans (Nat.le_mul_of_pos_left _ (pos j))
        · rw [prod_insert seen]
          exact Nat.mul_le_mul_left _ bound
      cases e : y j
      · simpa [readSet,charge,side,e] using step _ _ hl
      · simpa [readSet,charge,side,e] using step _ _ hr

/-- A still payable prefix is witnessed by a continuation hitting H.
The next probe may make that continuation impossible. -/
theorem last_probe {t q : Program C D} {y : D → Bool}
    {S : Set (C → Bool)} {m v a : ℕ} (p : Prefix t y q S m)
    (w : D → ℕ) (pos : ∀ i, 0 < w i) (H : Finset D)
    (limit : ∀ u, 2 ^ wrong u y t * charge w u y t ≤ 2*v)
    (live : ∃ x ∈ S, H ⊆ readSet x y t) (paid : a ≤ m+1) :
    2^a * Reserve.cost w H ≤ 4*v := by
  obtain ⟨x,ok,all⟩ := live
  have ext := (continuation p x ok).2
  have le : 2^m * Reserve.cost w H ≤ 2*v :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show m ≤ wrong x y t by omega))
      ((Ranked.subset_cost w pos all).trans (read_cost x y t w pos))).trans (limit x)
  calc
    _ ≤ 2^(m+1) * Reserve.cost w H := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) paid)
    _ = 2 * (2^m * Reserve.cost w H) := by rw [pow_succ',Nat.mul_assoc]
    _ ≤ _ := by omega

end CubeTree.Survey
