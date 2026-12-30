import Legendre

/-!
The cost of one cycle of mixed sign triples.
Each depth is relative to its row class. The opposite cycle in
a skew word negates all depths but has the same translation.
-/
namespace Legendre.OrbitCost
abbrev F := ZMod 3
set_option maxHeartbeats 2000000

def miss (a b : F) : ℕ := if a = b then 0 else 1

def symbol (p i : F) : ℤ := if p=i then -1 else 1

def apart (p q : F) : ℕ :=
  (if symbol p 0 = symbol q 0 then 0 else 1) +
  (if symbol p 1 = symbol q 1 then 0 else 1) +
  (if symbol p 2 = symbol q 2 then 0 else 1)

theorem one : ∀ p q : F, apart p q = 2 * miss p q := by decide

def cost (a b c z : F) : ℕ := apart (a+z) b + apart (b+z) c + apart (c+z) a

theorem cycle : ∀ a b c z : F, cost a b c z =
    if a+b+c = 0 then 6 * miss (b-a) z else 4 := by decide

theorem opposite : ∀ a b c z : F, cost (-a) (-b) (-c) (-z) = cost a b c z := by
  decide

theorem shifted : ∀ a b c z v : F, v ≠ 0 →
    6 ≤ cost a b c (z+v) + cost (-a) (-b) (-c) (-z+v) := by
  decide

theorem increment : ∀ a b c : F,
    c-b = (b-a) + (a+b+c) ∧ a-c = (b-a) + 2*(a+b+c) := by decide

theorem unique_rotation : ∀ a b c : F, a+b+c ≠ 0 →
    (if a=b then 1 else 0) + (if b=c then 1 else 0) + (if c=a then 1 else 0) = 1 := by
  decide

theorem central : ∀ a b : F, ∃ k v : F, a + (k+v) = 0 ∧ b + (-k+v) = 0 := by
  intro a b
  refine ⟨a-b, a+b, ?_⟩
  revert a b
  decide

end Legendre.OrbitCost
