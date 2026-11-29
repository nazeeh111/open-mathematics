import Parity

namespace Tangrams.RangeCover

open Upper Parity

structure PrefixTable {α : Type} (code : α → Nat → Nat) where
  mask : α → Nat → BitVec 5
  bin : α → BitVec 5 → List Nat
  zero : ∀ a, mask a 0 = 0
  step : ∀ a i, i < 256 → mask a (i + 1) = mask a i ^^^ BitVec.twoPow 5 (code a i)
  complete : ∀ a i, i ≤ 256 → i ∈ bin a (mask a i)

def intervalsFromBins {α : Type} {code : α → Nat → Nat}
    (table : PrefixTable code) (a b : α) (interior : Bool) : List (Nat × Nat) :=
  (List.range 32).flatMap fun label =>
    let mask := BitVec.ofNat 5 label
    let starts := (table.bin a mask).filter fun start =>
      start < 256 && (interior || decide (77 ≤ start))
    let finishes := if interior then
      (table.bin a mask).filter (fun pos => pos ≤ 256)
    else
      (table.bin b (table.mask a 256 ^^^ mask)).filter (fun pos => 0 < pos && pos ≤ 179)
    starts.flatMap fun start =>
      finishes.filterMap fun relative =>
        let finish := if interior then relative else 256 + relative
        if start < finish && finish ≤ start + 180 then
          some (start, finish - start)
        else none

private theorem joined_left {α : Type} {code : α → Nat → Nat}
    (table : PrefixTable code) (a b : α) {n : Nat} (bound : n ≤ 256) :
    prefixMask (ReadWindow code a b 0) n = table.mask a n := by
  induction n with
  | zero => exact (table.zero a).symm
  | succ n ih =>
    rw [prefixMask, table.step a n (by omega), ih (by omega)]
    simp [ReadWindow, show n < 256 by omega]

private theorem joined_right {α : Type} {code : α → Nat → Nat}
    (table : PrefixTable code) (a b : α) {n : Nat} (bound : n ≤ 256) :
    prefixMask (ReadWindow code a b 0) (256 + n) = table.mask a 256 ^^^ table.mask b n := by
  induction n with
  | zero => simp [table.zero, joined_left table a b (by decide : 256 ≤ 256)]
  | succ n ih =>
    change prefixMask (ReadWindow code a b 0) ((256 + n) + 1) = _
    rw [prefixMask, ih (by omega), table.step b n (by omega), BitVec.xor_assoc]
    simp [ReadWindow, show ¬256 + n < 256 by omega, show 256 + n - 256 = n by omega]

theorem mem_boundsFromBins {α : Type} {code : α → Nat → Nat}
    {table : PrefixTable code} {a b : α} {interior : Bool} {c : Nat × Nat}
    (member : c ∈ intervalsFromBins table a b interior) :
    c.1 < 256 ∧ 0 < c.2 ∧ c.2 ≤ 180 := by
  unfold intervalsFromBins at member
  obtain ⟨_, _, member⟩ := List.mem_flatMap.mp member
  obtain ⟨start, start_mem, member⟩ := List.mem_flatMap.mp member
  have hs := (List.mem_filter.mp start_mem).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hs, _⟩ := hs
  obtain ⟨relative, _, member⟩ := List.mem_filterMap.mp member
  let finish := if interior then relative else 256 + relative
  change (if start < finish && finish ≤ start + 180 then
    some (start, finish - start) else none) = some c at member
  split at member
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ho, hl⟩ := h
    simp only [Option.some.injEq] at member
    rw [← member]
    exact ⟨hs, by omega, by omega⟩
  · contradiction

theorem paired_memFromBins {α : Type} {code : α → Nat → Nat}
    (table : PrefixTable code) {a b : α} (interior : Bool) {start length : Nat}
    (hs : start < 256) (hp : 0 < length) (hl : length ≤ 180)
    (within : interior = true → start + length ≤ 256)
    (cross : interior = false → 256 < start + length)
    (paired : PairedFactor (ReadWindow code a b start) 0 length) :
    (start, length) ∈ intervalsFromBins table a b interior := by
  have hpBound : start + length ≤ 435 := by omega
  have he : evenRange (prefixMasks (ReadWindow code a b 0) 435) start length = true := by
    cases hb : evenRange (prefixMasks (ReadWindow code a b 0) 435) start length
    · exact False.elim (reject_readWindow_of_evenRange_false hpBound hb paired)
    · rfl
  have same : prefixMask (ReadWindow code a b 0) start =
      prefixMask (ReadWindow code a b 0) (start + length) := by
    unfold evenRange at he
    rw [get_prefixMasks _ (by omega : start ≤ 435), get_prefixMasks _ hpBound] at he
    exact beq_iff_eq.mp he
  rw [joined_left table _ _ (by omega : start ≤ 256)] at same
  let mask := table.mask a start
  have of_index : BitVec.ofNat 5 mask.toNat = mask := by simp
  unfold intervalsFromBins
  apply List.mem_flatMap.mpr
  refine ⟨mask.toNat, List.mem_range.mpr mask.isLt, ?_⟩
  dsimp only
  rw [of_index]
  apply List.mem_flatMap.mpr
  refine ⟨start, List.mem_filter.mpr ⟨table.complete a start (by omega), ?_⟩, ?_⟩
  · cases interior
    · have := cross rfl
      simp [hs, show 77 ≤ start by omega]
    · simp [hs]
  apply List.mem_filterMap.mpr
  cases interior
  · have hcross := cross rfl
    let relative := start + length - 256
    have hrel : 256 + relative = start + length := by dsimp [relative]; omega
    have hbound : relative ≤ 256 := by dsimp [relative]; omega
    have from_right := joined_right table a b hbound
    rw [hrel, ← same] at from_right
    have label : table.mask b relative = table.mask a 256 ^^^ mask := by
      change table.mask b relative = table.mask a 256 ^^^ table.mask a start
      rw [from_right]
      simp [← BitVec.xor_assoc]
    have hStart : start < start + length := by omega
    have hLength : start + length ≤ start + 180 := by omega
    refine ⟨relative, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · rw [← label]
        exact table.complete b relative hbound
      · simp [show 0 < relative by omega, show relative ≤ 179 by omega]
    · simp [hrel, hStart, hLength, show start + length - start = length by omega]
  · have hin := within rfl
    rw [joined_left table _ _ hin] at same
    have hm : mask = table.mask a (start + length) := same
    have hStart : start < start + length := by omega
    have hLength : start + length ≤ start + 180 := by omega
    refine ⟨start + length, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨?_, by simp [hin]⟩
      rw [hm]
      exact table.complete a _ hin
    · simp [hStart, hLength, show start + length - start = length by omega]

private theorem rebase_interior {α : Type} {code : α → Nat → Nat} {a b c : α}
    {start length : Nat} (bound : start + length ≤ 256)
    (paired : PairedFactor (ReadWindow code a b start) 0 length) :
    PairedFactor (ReadWindow code a c start) 0 length := by
  obtain ⟨tiles, count, coverage, pairs⟩ := paired
  refine ⟨tiles, count, coverage, ?_⟩
  intro tile htile
  obtain ⟨positive, order, inside, same⟩ := pairs tile htile
  refine ⟨positive, order, inside, ?_⟩
  intro j hj
  have hFirst : start + (0 + tile.first + j) < 256 := by omega
  have hSecond : start + (0 + tile.second + j) < 256 := by omega
  simpa only [ReadWindow, hFirst, hSecond, if_true] using same j hj

theorem local_of_checksFromBins {α : Type} {code : α → Nat → Nat}
    (table : PrefixTable code) (neighbor : α → α)
    (interiors : ∀ a c, c ∈ intervalsFromBins table a (neighbor a) true →
      ¬ PairedFactor (ReadWindow code a (neighbor a) c.1) 0 c.2)
    (crossings : ∀ a b, a ≠ b → ∀ c, c ∈ intervalsFromBins table a b false →
      ¬ PairedFactor (ReadWindow code a b c.1) 0 c.2) :
    LocalAvoidance code := by
  intro a b distinct start length hs hp hl paired
  by_cases h : start + length ≤ 256
  · have transferred := rebase_interior (c := neighbor a) h paired
    exact interiors a (start, length)
      (paired_memFromBins table true hs hp hl (fun _ => h) (by intro hi; contradiction)
        transferred) transferred
  · exact crossings a b distinct (start, length)
      (paired_memFromBins table false hs hp hl (by intro hi; contradiction) (by omega)
        paired) paired

end Tangrams.RangeCover
