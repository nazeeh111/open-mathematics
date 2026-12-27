import SourceCuts
import BinaryCuts
import SourceReplies
import BinaryReplies
import Fast
import Eligible
import SourceOptions
import BinaryOptions
import Initial
import FamilyData

/-!
The finite check and its interface to the source induction.
Every branch is proved by kernel evaluation on explicit masks.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

def sourceMachine : Machine Letter :=
  ⟨source, SourceCuts.cfg, sourceBoard, 44, SourceOptions.table⟩

def binaryMachine : Machine Bit :=
  ⟨codingOne, BinaryCuts.cfg, binaryBoard, 100, BinaryOptions.table⟩

theorem sourceMachine_correct : Correct sourceMachine :=
  ⟨by decide, SourceCuts.split, sourceBoard_verified, SourceOptions.table_ok⟩

theorem binaryMachine_correct : Correct binaryMachine :=
  ⟨by decide, BinaryCuts.split, binaryBoard_verified, BinaryOptions.table_ok⟩

def slot (n : Nat) : Slot := (⟨n / 2 % 4,Nat.mod_lt _ (by decide)⟩,n%2 == 1)

def sequence : Nat → Nat → List Slot
  | 0, _ => []
  | fuel+1,n =>
    if n = 0 then [] else slot (n%16-1) :: sequence fuel (n/16)

def order (j i : Nat) := sequence 8 ((Data.orders j >>> (32*i)) % 4294967296)

def sourceTest (j : Nat) : Bool :=
  let goal := Data.catalog.goal j
  shortBase goal &&
    viable sourceMachine goal (order j)
      (replyCheck SourceReplies.chart sourceMachine (follow Data.catalog))

def initialTest (j i : Nat) : Bool :=
  fastBranch binaryMachine (roots[j]?.getD (initialShort 0)) i
    (order (Data.catalog.size+j) i)
    (replyCheck BinaryReplies.chart binaryMachine (follow Data.catalog))

theorem closed_of_test (checks : ∀ j, j < Data.catalog.size → sourceTest j = true) :
    ∀ n, ¬ Data.catalog.survives (iterate n) := by
  apply source_closed sourceMachine_correct rfl SourceReplies.supported
  intro j bound
  obtain ⟨base,test⟩ := Bool.and_eq_true_iff.mp (checks j bound)
  exact ⟨base,order j,viable_checked test⟩

theorem avoided_of_test
    (checks : ∀ j, j < Data.catalog.size → sourceTest j = true)
    (initials : ∀ j, j < roots.length → ∀ i, i < 16 → initialTest j i = true) :
    Avoids firstCandidate.limit := by
  intro h
  obtain ⟨I,hI,n,inside⟩ := initial_reduction h
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hI
  have valid : verified binaryMachine roots[j] (order (Data.catalog.size+j))
      (replyCheck BinaryReplies.chart binaryMachine (follow Data.catalog)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [←fastBranch_eq]
    simpa only [initialTest,List.getElem?_eq_getElem hj,Option.getD_some]
      using initials j hj i (List.mem_range.mp hi)
  exact refute_step binaryMachine_correct BinaryReplies.supported valid
    (closed_of_test checks n) inside

#print axioms sourceMachine_correct
#print axioms binaryMachine_correct
#print axioms avoided_of_test

end FormulaAvoidability.B5.Marked
