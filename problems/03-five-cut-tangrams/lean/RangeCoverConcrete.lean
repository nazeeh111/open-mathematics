import RangeCoverBins
import RangeCoverData

namespace Tangrams.ConcreteRange

open ConcreteWindow17 (code)

private def rowCheck (a : Fin 17) : Bool :=
  (mask a 0 == 0) && (List.range 257).all fun i =>
    (bin a (mask a i)).contains i &&
    (decide (i < 256) == false ||
      mask a (i + 1) == mask a i ^^^ BitVec.twoPow 5 (code a i))

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem checked_0 : rowCheck 0 = true := by decide +kernel
private theorem checked_1 : rowCheck 1 = true := by decide +kernel
private theorem checked_2 : rowCheck 2 = true := by decide +kernel
private theorem checked_3 : rowCheck 3 = true := by decide +kernel
private theorem checked_4 : rowCheck 4 = true := by decide +kernel
private theorem checked_5 : rowCheck 5 = true := by decide +kernel
private theorem checked_6 : rowCheck 6 = true := by decide +kernel
private theorem checked_7 : rowCheck 7 = true := by decide +kernel
private theorem checked_8 : rowCheck 8 = true := by decide +kernel
private theorem checked_9 : rowCheck 9 = true := by decide +kernel
private theorem checked_10 : rowCheck 10 = true := by decide +kernel
private theorem checked_11 : rowCheck 11 = true := by decide +kernel
private theorem checked_12 : rowCheck 12 = true := by decide +kernel
private theorem checked_13 : rowCheck 13 = true := by decide +kernel
private theorem checked_14 : rowCheck 14 = true := by decide +kernel
private theorem checked_15 : rowCheck 15 = true := by decide +kernel
private theorem checked_16 : rowCheck 16 = true := by decide +kernel

private theorem checked (a : Fin 17) : rowCheck a = true := by
  have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨
      a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨
      a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 := by omega
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact (show a = 0 from Fin.ext h).symm ▸ checked_0
  · exact (show a = 1 from Fin.ext h).symm ▸ checked_1
  · exact (show a = 2 from Fin.ext h).symm ▸ checked_2
  · exact (show a = 3 from Fin.ext h).symm ▸ checked_3
  · exact (show a = 4 from Fin.ext h).symm ▸ checked_4
  · exact (show a = 5 from Fin.ext h).symm ▸ checked_5
  · exact (show a = 6 from Fin.ext h).symm ▸ checked_6
  · exact (show a = 7 from Fin.ext h).symm ▸ checked_7
  · exact (show a = 8 from Fin.ext h).symm ▸ checked_8
  · exact (show a = 9 from Fin.ext h).symm ▸ checked_9
  · exact (show a = 10 from Fin.ext h).symm ▸ checked_10
  · exact (show a = 11 from Fin.ext h).symm ▸ checked_11
  · exact (show a = 12 from Fin.ext h).symm ▸ checked_12
  · exact (show a = 13 from Fin.ext h).symm ▸ checked_13
  · exact (show a = 14 from Fin.ext h).symm ▸ checked_14
  · exact (show a = 15 from Fin.ext h).symm ▸ checked_15
  · exact (show a = 16 from Fin.ext h).symm ▸ checked_16

private theorem entryChecked (a : Fin 17) (i : Nat) (hi : i ≤ 256) :
    (bin a (mask a i)).contains i = true ∧
    (decide (i < 256) == false ||
      mask a (i + 1) == mask a i ^^^ BitVec.twoPow 5 (code a i)) = true := by
  exact Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked a)).2 i
      (List.mem_range.mpr (by omega)))

def table : RangeCover.PrefixTable code where
  mask := mask
  bin := bin
  zero := fun a => beq_iff_eq.mp (Bool.and_eq_true_iff.mp (checked a)).1
  step := by
    intro a i hi
    have step := (entryChecked a i (by omega)).2
    simpa [hi] using step
  complete := by
    intro a i hi
    exact List.contains_iff_mem.mp (entryChecked a i hi).1

def intervals (a b : Fin 17) (interior : Bool) : List (Nat × Nat) :=
  RangeCover.intervalsFromBins table a b interior

theorem mem_bounds {a b : Fin 17} {interior : Bool} {c : Nat × Nat}
    (member : c ∈ intervals a b interior) :
    c.1 < 256 ∧ 0 < c.2 ∧ c.2 ≤ 180 :=
  RangeCover.mem_boundsFromBins member

theorem local_of_checks (neighbor : Fin 17 → Fin 17)
    (interiors : ∀ a c, c ∈ intervals a (neighbor a) true →
      ¬ Upper.PairedFactor (Upper.ReadWindow code a (neighbor a) c.1) 0 c.2)
    (crossings : ∀ a b, a ≠ b → ∀ c, c ∈ intervals a b false →
      ¬ Upper.PairedFactor (Upper.ReadWindow code a b c.1) 0 c.2) :
    Upper.LocalAvoidance code :=
  RangeCover.local_of_checksFromBins table neighbor interiors crossings

#print axioms local_of_checks
end Tangrams.ConcreteRange
