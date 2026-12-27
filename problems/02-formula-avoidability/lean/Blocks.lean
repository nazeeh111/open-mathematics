import Machines

/-! Arithmetic bookkeeping for independently checked consecutive ranges. -/

namespace FormulaAvoidability.B5.Marked

def Checked (test : Nat → Bool) (start size : Nat) : Prop :=
  (List.range size).all (fun i => test (start + i)) = true

instance (test : Nat → Bool) (start size : Nat) : Decidable (Checked test start size) := by
  unfold Checked
  infer_instance

theorem Checked.at_index {test : Nat → Bool} {start size : Nat}
    (h : Checked test start size) (i : Nat) (lo : start ≤ i) (hi : i < start+size) :
    test i = true := by
  have e := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at e

theorem Checked.join {test : Nat → Bool} {start left right : Nat}
    (h : Checked test start left) (k : Checked test (start+left) right) :
    Checked test start (left+right) := by
  apply List.all_eq_true.mpr
  intro i mem
  have lt := List.mem_range.mp mem
  by_cases low : i < left
  · exact h.at_index _ (by omega) (by omega)
  · exact k.at_index _ (by omega) (by omega)

theorem Checked.all {test : Nat → Bool} {size : Nat} (h : Checked test 0 size) :
    ∀ i, i < size → test i = true :=
  fun i hi => h.at_index i (Nat.zero_le i) (by omega)

def flatInitial (x : Nat) : Bool := initialTest (x/16) (x%16)

theorem allInitial (ok : Checked flatInitial 0 96) :
    ∀ j, j < roots.length → ∀ i, i < 16 → initialTest j i = true := by
  intro j hj i hi
  have len : roots.length = 6 := rfl
  have passed := ok.all (16*j+i) (by omega)
  rw [flatInitial,show (16*j+i)/16 = j by omega,show (16*j+i)%16 = i by omega] at passed
  exact passed

open Descent

/-- Split the domain at a single depth into arithmetic classes. The
choice of hash affects memory use, never coverage. -/
def shard (count salt : Nat) (x : Event) := x.part.mask % salt % count

def smallRun (B : Board β) (d : Palette) (clips : Clips) (done : Values → Bool)
    (count salt group : Nat) : List Slot → Nat → Known → Values → Bool
  | [], _, known, R => everySlot.all known && done R
  | i :: is, depth, known, R =>
    let now := put known i true
    let check := sieve B R i (tests now i clips)
    match depth with
    | 0 => (d i).all fun x =>
      if shard count salt x == group && check x.part then
        fast B d clips done is now (put R i x) else true
    | k+1 => (d i).all fun x =>
      if check x.part then
        smallRun B d clips done count salt group is k now (put R i x) else true

private theorem combineRuns {B : Board β} {d : Palette} {clips : Clips}
    {done : Values → Bool} {count salt : Nat} (pos : 0 < count)
    {seq : List Slot} {depth : Nat} {known : Known} {R : Values}
    (ok : ∀ g, g < count → smallRun B d clips done count salt g seq depth known R = true) :
    fast B d clips done seq known R = true := by
  induction seq generalizing depth known R with
  | nil => exact ok 0 pos
  | cons i is ih =>
    rw [fast]
    apply List.all_eq_true.mpr
    intro x mem
    split
    · rename_i passesTest
      cases depth with
      | zero =>
        have good := ok (shard count salt x) (Nat.mod_lt _ pos)
        rw [smallRun] at good
        have step := List.all_eq_true.mp good _ mem
        simpa only [beq_self_eq_true,passesTest,Bool.true_and,↓reduceIte] using step
      | succ depth =>
        apply ih (depth := depth)
        intro g hg
        have good := ok g hg
        rw [smallRun] at good
        have step := List.all_eq_true.mp good _ mem
        simpa only [passesTest,↓reduceIte] using step
    · rfl

def smallBranch (E : Machine β) (I : Instance β) (i : Nat)
    (seq : List Slot) (close : GoalCheck) (depth count salt group : Nat) : Bool :=
  let live := liveOf i
  let d := palette E.B (E.options I) live
  let rows := compiled E.B live I.pats
  let clips := lines rows
  if everySlot.any (fun j => (d j).isEmpty) then true
  else clips.all (fun u => decide (space d u ≤ E.k)) &&
    (if passes E.B (initial d) (clips.flatMap (fun s =>
      if s.all (visible (single d)) then [s] else [])) then
      smallRun E.B d clips (close live rows) count salt group seq depth (single d) (initial d)
    else true)

private theorem combineBranches {E : Machine β} {I : Instance β} {i : Nat}
    {seq : List Slot} {close : GoalCheck} {depth count salt : Nat} (pos : 0 < count)
    (ok : ∀ g, g < count → smallBranch E I i seq close depth count salt g = true) :
    fastBranch E I i seq close = true := by
  unfold smallBranch at ok
  unfold fastBranch
  dsimp only at ok ⊢
  split
  · rfl
  · rename_i haveCandidates
    have dry := ok 0 pos
    rw [if_neg haveCandidates,Bool.and_eq_true] at dry
    apply Bool.and_eq_true_iff.mpr
    refine ⟨dry.1,?_⟩
    split
    · rename_i ready
      apply combineRuns (salt:=salt) (depth:=depth) pos
      intro g hg
      have h := ok g hg
      rw [if_neg haveCandidates, if_pos ready,Bool.and_eq_true] at h
      exact h.2
    · rfl

def smallInitial (x depth count salt g : Nat) : Bool :=
  smallBranch binaryMachine (roots[x/16]?.getD (initialShort 0)) (x%16)
    (order (Data.catalog.size+x/16) (x%16))
    (replyCheck BinaryReplies.chart binaryMachine (follow Data.catalog)) depth count salt g

theorem mergeInitial {x depth count salt : Nat} (pos : 0 < count)
    (complete : Checked (smallInitial x depth count salt) 0 count) :
    Checked flatInitial x 1 := by
  have test : flatInitial x = true :=
    combineBranches (salt:=salt) (depth:=depth) pos complete.all
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.mem_range] at hi
  rw [show i = 0 by omega, Nat.add_zero]
  exact test

#print axioms mergeInitial

#print axioms Checked.join

end FormulaAvoidability.B5.Marked
