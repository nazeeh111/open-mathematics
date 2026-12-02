import PeriodEight136
import FromGolay

namespace Flag136
open Golay FromGolay Descent136 PeriodEight136

/-- The regular and period-eight alternatives appearing in the executable
length-136 descent test, using its low 128-bit comparison mask. -/
def flagged (s : Nat) : Bool :=
  (params.map fun (r,o) => mask r o).contains s ||
    decide ((s ^^^ (s >>> 8)) &&& (2^128-1) = 0)

private theorem bytePeriod (s : Nat) (ok : (s ^^^ (s >>> 8)) &&& (2^128-1) = 0) :
    ∀ i, i<136 → (s%256).testBit (i%8) = s.testBit i := by
  have rep (j : Nat) (hj : j<128) : s.testBit j = s.testBit (8+j) := by
    have v := congrArg (fun x : Nat => x.testBit j) ok
    change (((s ^^^ (s >>> 8)) &&& (2^128-1)).testBit j) = (0:Nat).testBit j at v
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      decide_eq_true hj,Bool.and_true,Nat.zero_testBit] at v
    cases ha : s.testBit j <;> cases hb : s.testBit (8+j) <;> simp_all
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases small : i<8
    · change (s%2^8).testBit (i%8) = _
      rw [Nat.mod_eq_of_lt small,Nat.testBit_mod_two_pow]
      simp only [decide_eq_true small,Bool.true_and,Bool.and_true]
    · have old := ih (i-8) (by omega) (by omega)
      rw [show (i-8)%8=i%8 by omega] at old
      rw [old,rep _ (by omega),show 8+(i-8)=i by omega]

theorem descent (s : Nat) (hs : flagged s=true) (x y : Row)
    (hx : binary 136 x) (hy : binary 136 y) (hc : complementary 136 x y)
    (hm : ∀ i, i<136 → s.testBit i = decide (x i=y i)) :
    ∃ a b, binary 68 a ∧ binary 68 b ∧ complementary 68 a b := by
  simp only [flagged,Bool.or_eq_true,List.contains_iff_mem,List.mem_map,decide_eq_true_eq] at hs
  rcases hs with ⟨⟨r,o⟩,hr,he⟩ | hp
  · change mask r o = s at he
    subst s; exact regular_descends r o hr x y hx hy hc hm
  · apply periodic_descends ⟨s%256,Nat.mod_lt _ (by decide)⟩ x y hx hy hc
    intro i hi
    exact (bytePeriod s hp i hi).trans (hm i hi)

theorem reversed_descent (s : Nat) (hs : flagged s=true) (x y : Row)
    (hx : binary 136 x) (hy : binary 136 y) (hc : complementary 136 x y)
    (hm : ∀ i, i<136 → s.testBit i = decide (x i=y (135-i))) :
    ∃ a b, binary 68 a ∧ binary 68 b ∧ complementary 68 a b := by
  let r := reflect 136 y
  have lookup (i : Nat) (hi : i<136) : r i=y (135-i) := by
    simp [r,reflect,GolaySelector.intReverse,show i≤135 by omega]
  apply descent s hs x r hx
  · intro i hi; rw [lookup i hi]; apply hy; omega
  · intro k hk hn
    change corr 136 k x + corr 136 k (reflect 136 y)=0
    rw [corr_reflect]; exact hc k hk hn
  · intro i hi; rw [lookup i hi]; exact hm i hi

#print axioms descent
#print axioms reversed_descent
end Flag136
