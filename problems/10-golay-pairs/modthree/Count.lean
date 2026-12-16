import Word
namespace RationalGolay
namespace Three
open Finset

set_option maxHeartbeats 480000
set_option Elab.async false

def wt (x : F) : ℕ := if x=0 then 0 else 1

def size (v : FCol) (j : ℕ) :=
  ∑ i ∈ range j, (wt (v i).1 + wt (v i).2)

theorem local_bound : ∀ t x y : F,
    wt (x-t*y) + wt (t*x+y) ≤ 2^(if t=0 then 0 else 1 : ℕ)*(wt x+wt y) := by
  decide

theorem step (v : FCol) (t : F) (j : ℕ) :
    size (act t v) j ≤ 2^(if t=0 then 0 else 1 : ℕ)*size v j := by
  let a (i : ℕ) := wt ((v i).1-t*(v i).2)
  let b (i : ℕ) := wt (t*(v i).1+(v i).2)
  let c (i : ℕ) := wt (act t v i).2
  have l : (∑ i ∈ range j, c i) ≤ ∑ i ∈ range j, b i := by
    calc
      _ ≤ ∑ i ∈ range (j+1), c i := sum_le_sum_of_subset
        (range_mono (Nat.le_succ j))
      _ = ∑ i ∈ range j, b i := by
        rw [sum_range_succ']
        change (∑ i ∈ range j, b i)+0 = _
        exact Nat.add_zero _
  unfold size
  rw [sum_add_distrib, mul_sum]
  calc
    _ ≤ (∑ i ∈ range j, a i) + (∑ i ∈ range j, b i) := Nat.add_le_add_left l _
    _ ≤ _ := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro i _
      exact local_bound _ _ _

theorem upper (l : List F) (j : ℕ) :
    size (word l) j ≤ 2^active l := by
  induction l with
  | nil =>
    cases j with
    | zero => simp [size]
    | succ j =>
      unfold size
      rw [sum_range_succ']
      simp [word,wt,active]
  | cons t l ih =>
    rw [word,active,pow_add]
    exact (step _ _ _).trans (Nat.mul_le_mul_left _ ih)

#print axioms upper
end Three
end RationalGolay
