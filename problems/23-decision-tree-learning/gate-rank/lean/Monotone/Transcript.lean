import Monotone.Packing
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A change of center, and the passage from transcripts to directional pairs.
All sums include multiplicities indexed by an arbitrary type of occurrences.
-/
namespace CubeTree.Transcript

open Finset
open CubeTree.Packing

variable {I J A B : Type} [Fintype I] [DecidableEq I]

def gap (w : I → ℚ) (x y : I → Bool) :=
  ∑ i, if x i = y i then 0 else w i

def Safe (f : (I → Bool) → A) (x : I → Bool) (w : I → ℚ) : Prop :=
  ∀ z, f z ≠ f x → 1 ≤ gap w x z

omit [DecidableEq I] in
theorem triangle (x y z : I → Bool) (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) :
    gap w x z ≤ gap w x y + gap w y z := by
  unfold gap
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  cases a : x i <;> cases b : y i <;> cases c : z i <;> simp [a,b,c,hw i]

omit [DecidableEq I] in
theorem extend (x y : I → Bool) (f : (I → Bool) → A) (g : (I → Bool) → B)
    (w v : I → ℚ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (first : Safe f x w) (second : Safe g y v) (near : gap w x y < 3/4) :
    Safe (fun t => (f t, g t)) y (fun i => 4*w i + v i) := by
  intro z h
  have e : f y = f x := by
    by_contra c
    linarith [first y c]
  have eq : gap (fun i => 4*w i + v i) y z = 4*gap w y z + gap v y z := by
    unfold gap
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases a : y i = z i <;> simp [a]
  rw [eq]
  by_cases a : f z = f x
  · have diff : g z ≠ g y := fun b => h (Prod.ext (a.trans e.symm) b)
    have n : 0 ≤ gap w y z := sum_nonneg fun i _ => by split <;> simp [hw i]
    linarith [second z diff]
  have n : 0 ≤ gap v y z := sum_nonneg fun i _ => by split <;> simp [hv i]
  linarith [first z a, triangle x y z w hw]

def edgePoint (x : I → Bool) (P N : Finset I) (b : Bool) (i : I) : Bool :=
  if i ∈ P then (if i ∈ N then b else true) else
  if i ∈ N then false else x i

theorem edge_weight (f : (I → Bool) → Bool) (t : (I → Bool) → A)
    (x : I → Bool) (w : I → ℚ) (X P N : Finset I) (hw : ∀ i, 0 ≤ w i)
    (safe : Safe t x w)
    (decode : ∀ y z, (∀ i ∈ X, y i = z i) → t y = t z → f y = f z)
    (pos : Forces f true P) (neg : Forces f false N)
    (off : ∀ i ∈ X, i ∈ P → i ∉ N) :
    1 ≤ ∑ i ∈ P ∪ N, w i := by
  let y := edgePoint x P N
  have low : f (y false) = false :=
    neg _ fun i h => by simp [y,edgePoint,h]
  have high : f (y true) = true :=
    pos _ fun i h => by simp [y,edgePoint,h]
  have fixed : ∀ i ∈ X, y true i = y false i := by
    intro i h
    by_cases hi : i ∈ P
    · simp [y,edgePoint,hi,off i h hi]
    simp [y,edgePoint,hi]
  obtain ⟨b, diff⟩ : ∃ b, t (y b) ≠ t x := by
    by_contra! he
    have bad := decode _ _ fixed ((he true).trans (he false).symm)
    simp [low, high] at bad
  refine (safe _ diff).trans ?_
  calc
    gap w x (y b) ≤ ∑ i, if i ∈ P ∪ N then w i else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : i ∈ P ∪ N
      · rw [if_pos h]
        split
        · exact hw i
        · exact le_rfl
      rw [if_neg h]
      have hp : i ∉ P := fun a => h (mem_union_left N a)
      have hn : i ∉ N := fun a => h (mem_union_right P a)
      simp [y,edgePoint,hp,hn]
    _ = _ := by rw [← sum_filter]; congr 1; ext i; simp

omit [Fintype I] in
theorem exceptional (T : Finset J) (p : J → I) (μ : J → ℚ) (X : Finset I)
    (cap : ∀ i, (∑ j ∈ T, if p j = i then μ j else 0) ≤ 1) :
    (∑ j ∈ T, if p j ∈ X then μ j else 0) ≤ (X.card : ℚ) := by
  calc
    _ = ∑ i ∈ X, ∑ j ∈ T, if p j = i then μ j else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by simp
    _ ≤ ∑ _i ∈ X, (1:ℚ) := sum_le_sum fun i _ => cap i
    _ = _ := by simp

theorem heavy_vote (T : Finset J) (F : J → Finset I) (p : J → I)
    (μ : J → ℚ) (w : I → ℚ) (X : Finset I)
    (nn : ∀ j ∈ T, 0 ≤ μ j) (hw : ∀ i, 0 ≤ w i)
    (hit : ∀ j ∈ T, p j ∉ X → 1 ≤ ∑ i ∈ F j, w i)
    (cap : ∀ i, (∑ j ∈ T, if p j = i then μ j else 0) ≤ 1) :
    (∑ j ∈ T, μ j) ≤ X.card + ∑ i, w i * load T F μ i := by
  have point (j : J) (hj : j ∈ T) :
      μ j ≤ (if p j ∈ X then μ j else 0) +
        ∑ i, w i * (if i ∈ F j then μ j else 0) := by
    have eq : (∑ i, w i * (if i ∈ F j then μ j else 0)) =
        (∑ i ∈ F j, w i) * μ j := by
      simp [mul_ite, ← sum_filter, sum_mul]
    rw [eq]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun i _ => hw i) (nn j hj))
    next h =>
      rw [zero_add]
      exact le_mul_of_one_le_left (nn j hj) (hit j hj h)
  apply (sum_le_sum point).trans
  rw [sum_add_distrib, sum_comm (s := T) (t := univ)]
  exact add_le_add (exceptional T p μ X cap) (by simp [load,mul_sum])

end CubeTree.Transcript
