import ResidualCore
import FanCharge

/-! Test a subpath without replacing it by a new hinge.
All step indices in the interval are original indices. Column j
is retained, so the steps form the half-open interval [i,j). -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- The same signed correction aligns both ends of the interval. -/
def UniformCuts (r : Road) (i j : Nat) :=
  ∀ k, i ≤ k → k < j → r.straight k →
    2*r.wind i k = r.base i - r.level i ∧
    2*r.wind j k = r.base i - r.level i

theorem block_level (r : Road) (i j k : Nat) :
    (r.sectionAt i j).level k + r.level i =
      r.level (i+k) + r.base i := by
  rw [rest_level,sectionAt,level,front_letters]
  change r.base i + turn ((r.rest i).letters 0 k) + _ = _
  omega

theorem Active.block_at (a : r.Active) (u : j ≤ r.len)
    (w : i+k < j) (p : r.straight (i+k)) :
    ((r.sectionAt i j).level k = (r.sectionAt i j).base k -
        2*((r.sectionAt i j).paint k * total ((r.sectionAt i j).signal k) k) ∧
      total ((r.sectionAt i j).signal k) (j-i) =
        (if r.dir (i+k) then -r.weight (i+k) else 0)) ↔
    (2*r.wind i (i+k) = r.base i - r.level i ∧
      2*r.wind j (i+k) = r.base i - r.level i) := by
  have h := r.block_level i j k
  have t := a _ (Nat.lt_of_lt_of_le w u) p
  have e := r.total_rest i k k
  have f := r.total_rest i k (j-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at f
  rw [← t.2, wind, crossing, if_neg (by omega : ¬i+k<i),
    wind, crossing, if_pos w, f, Int.mul_sub, Int.mul_add]
  have m := t.1
  rw [e, Int.mul_add] at m
  change ((r.sectionAt i j).level k = r.base (i+k) -
      2*(r.paint (i+k) * total ((r.rest i).signal k) k) ∧
      total ((r.rest i).signal k) (j-i) = total (r.signal (i+k)) r.len) ↔ _
  have v : r.paint (i+k)=1 ∨ r.paint (i+k) = -1 := by
    unfold paint orientWall
    split <;> split <;> decide
  rcases v with v|v <;> simp only [v, Int.one_mul, Int.neg_mul] at m ⊢ <;> omega

theorem Active.block_iff (a : r.Active) (u : j ≤ r.len) :
    (r.sectionAt i j).Active ↔ r.UniformCuts i j := by
  constructor
  · intro v k l h p
    have b := Nat.add_sub_of_le l
    have w : i+(k-i)<j := by omega
    have t : r.straight (i+(k-i)) := by rwa [b]
    have y := (a.block_at u w t).mp (v (k-i) (by rw [section_size]; omega) t)
    rwa [b] at y
  intro z k l p
  rw [section_size] at l
  have w : i+k<j := by omega
  exact (a.block_at u w p).mpr (z _ (Nat.le_add_right _ _) w p)

#print axioms Active.block_iff
end Morgan.Bank.Road
