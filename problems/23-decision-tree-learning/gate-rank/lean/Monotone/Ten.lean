import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite certificate for the increasing ten-bit gate. The low word
encodes the x's. Branches 1 to 5 request one data bit, while codes 0
and 6 denote the two constant answers. -/
namespace CubeTree.Ten

def branch : ℕ → ℕ
| 18 | 19 => 1
| 5 | 7 => 2
| 10 | 14 => 3
| 20 | 28 => 4
| 9 | 25 => 5
| 11 | 13 | 15 | 21 | 22 | 23 | 26 | 27 | 29 | 30 | 31 => 6
| _ => 0

def trigger : ℕ → ℕ
| 0 => 18
| 1 => 5
| 2 => 10
| 3 => 20
| _ => 9

def gate (x : Fin 32) (y : ℕ → Bool) : Bool :=
  if branch x = 0 then false else
  if branch x = 6 then true else y (branch x - 1)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem rising : ∀ x z : Fin 32, (x.val &&& z.val) = x.val →
    branch x = 0 ∨ branch x = branch z ∨ branch z = 6 := by decide +kernel

theorem increasing (x z : Fin 32) (y w : ℕ → Bool) (h : x.val &&& z.val = x.val)
    (inc : ∀ i, y i = true → w i = true) (a : gate x y = true) :
    gate z w = true := by
  rcases rising x z h with e|e|e
  · simp [gate,e] at a
  · unfold gate at a ⊢
    rw [e] at a
    split <;> rename_i hz
    · simp [hz] at a
    split
    · rfl
    · rename_i hn
      exact inc _ (by simpa [hz, hn] using a)
  · simp [gate,e]

/-- The pair cannot interact. The data branch is chosen at both
values of the paired control, or at neither. -/
theorem paired : ∀ x : Fin 32, ∀ i : Fin 5,
    branch x = i.val + 1 ↔ (x.val ||| 2^i.val) = (trigger i.val ||| 2^i.val) := by
  decide +kernel

theorem data : ∀ i : Fin 5, trigger i.val &&& 2^i.val = 0 ∧
    branch (trigger i.val) = i.val+1 ∧ branch (trigger i.val + 2^i.val) = i.val+1 := by
  decide +kernel

theorem control : ∀ i : Fin 5,
    branch (31 - trigger i.val - 2^i.val) = 0 ∧ branch (31 - trigger i.val) = 6 := by
  decide +kernel

/-- Conditional mean of the sign gate under uniform data bits. -/
def core (x : ℕ) : ℤ :=
  if branch x = 0 then -1 else if branch x = 6 then 1 else 0

def count (n : ℕ) :=
  (n%2) + (n/2)%2 + (n/4)%2 + (n/8)%2 + (n/16)%2

def walsh (a : ℕ) : ℤ :=
  ((List.range 32).map fun x => if count (x &&& a)%2 = 0 then core x else -core x).sum

theorem balanced : walsh 0 = 0 := by decide +kernel

def energy (k : ℕ) : ℤ :=
  ((List.range 32).map fun a => if count a = k then (walsh a)^2 else 0).sum

theorem spectrum :
    energy 0 = 0 ∧ energy 1 = 500 ∧ energy 2 = 160 ∧
    energy 3 = 40 ∧ energy 4 = 0 ∧ energy 5 = 4 := by decide +kernel

end CubeTree.Ten
