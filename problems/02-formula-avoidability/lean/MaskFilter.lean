import Blocks

/-!
A fast preliminary test for a large domain. In the longest currently
available strip, use the segment before the first occurrence of the
new slot and the segment between its first and second occurrences.
Both resulting masks are shared by all the candidates for the slot.
-/

namespace FormulaAvoidability.B5.Marked.Filter

open Descent

structure Frame where
  before : Piece
  nextMask : Option Nat

def frame (B : Board β) (R : Values) (i : Slot) : List Part → Frame
  | [] => ⟨B.blank,none⟩
  | a::t =>
    let q := frame B R i t
    if mentions i a then ⟨B.blank,some q.before.mask⟩
    else ⟨(atom R a).cat q.before,q.nextMask⟩

def Frame.hit (q : Frame) (x : Piece) (p : Nat) : Prop :=
  q.before.mask.testBit p = true ∧
  ∀ m, q.nextMask = some m →
    (x.mask &&& (m >>> x.span)).testBit (p + q.before.span) = true

def Frame.possible (q : Frame) : Piece → Bool :=
  match q.nextMask with
  | none => fun _ => true
  | some m =>
    let left := q.before.mask <<< q.before.span
    fun x => ((x.mask &&& (m >>> x.span)) &&& left) != 0

variable {B : Board β} {R : Values} {i : Slot} {x : Event} {s : List Part} {p : Nat}

private theorem board_hit (h : (run B R s).mask.testBit p = true) :
    B.full.testBit p = true := by
  induction s generalizing p with
  | nil => exact h
  | cons a t ih =>
    have high := ih (p := p+(atom R a).span) ((Piece.test_cat _ _ _).mp h).2
    rw [Board.full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at high ⊢
    omega

theorem frame_hit (h : (run B (put R i x) s).mask.testBit p = true) :
    (frame B R i s).hit x.part p := by
  induction s generalizing p with
  | nil => exact ⟨h,by intro m bad; contradiction⟩
  | cons a s ih =>
    obtain ⟨front,back⟩ := (Piece.test_cat p (atom (put R i x) a)
      (run B (put R i x) s)).mp h
    rw [frame]
    split
    · rename_i current
      have eq : atom (put R i x) a = x.part := by
        cases a with
        | inl u => contradiction
        | inr j =>
          have e : j = i := eq_of_beq current
          simp [atom,put,e]
      rw [eq] at front back
      refine ⟨board_hit h,?_⟩
      intro m hm
      change some (frame B R i s).before.mask = some m at hm
      rw [← Option.some.inj hm]
      exact (Piece.test_cat _ x.part (frame B R i s).before).mpr ⟨front,(ih back).1⟩
    · rename_i other
      have eq : atom (put R i x) a = atom R a := by
        cases a with
        | inl => rfl
        | inr j =>
          have ne : j ≠ i := by intro same; simp [mentions,same] at other
          simp [atom,put,ne]
      rw [eq] at front back
      have tail := ih back
      refine ⟨(Piece.test_cat _ (atom R a) _).mpr ⟨front,tail.1⟩,?_⟩
      intro m hm
      change (_ : Nat).testBit (p + ((atom R a).span + (frame B R i s).before.span)) = true
      rw [← Nat.add_assoc]
      exact tail.2 m hm

theorem Frame.hit.possible {q : Frame} {u : Piece} (h : q.hit u p) : q.possible u = true := by
  unfold Frame.possible
  cases eq : q.nextMask with
  | none => rfl
  | some m =>
    have bit := h.2 m eq
    have more : (q.before.mask <<< q.before.span).testBit (p+q.before.span) = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel]
      exact ⟨by omega,h.1⟩
    have total : ((u.mask &&& (m >>> u.span)) &&&
        (q.before.mask <<< q.before.span)).testBit (p+q.before.span) = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨bit,more⟩
    apply bne_iff_ne.mpr
    intro zero
    simp [zero] at total

def longest : Clips → List Part
  | [] => []
  | a::s =>
    let tail := longest s
    if a.length < tail.length then tail else a

private theorem from_input (ts : Clips) : longest ts = [] ∨ longest ts ∈ ts := by
  induction ts with
  | nil => exact Or.inl rfl
  | cons s ts ih =>
    rw [longest]
    split
    · exact ih.imp_right (List.mem_cons_of_mem _)
    · exact Or.inr List.mem_cons_self

def screened (B : Board β) (R : Values) (i : Slot) (ts : Clips) : Piece → Bool :=
  let quick := (frame B R i (longest ts)).possible
  let test := sieve B R i ts
  fun x => quick x && test x

theorem screened_eq (B : Board β) (R : Values) (i : Slot) (ts : Clips) (x : Event) :
    screened B R i ts x.part = sieve B R i ts x.part := by
  unfold screened
  cases h : sieve B R i ts x.part with
  | false => simp
  | true =>
    rw [Bool.and_true]
    rcases from_input ts with empty | mem
    · rw [empty]; rfl
    rw [sieve_eq] at h
    have nz := bne_iff_ne.mp (List.all_eq_true.mp h _ mem)
    have placed : Placed B (put R i x) (longest ts) := by
      apply Classical.byContradiction
      intro no
      apply nz
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr (fun yes => no ⟨k,yes⟩)
    obtain ⟨k,hk⟩ := placed
    exact (frame_hit hk).possible


def tight (B : Board β) (dom : Palette) (clips : Clips) (done : Values → Bool) :
    List Slot → Known → Values → Bool
  | [], known, R => everySlot.all known && done R
  | i :: is, known, R =>
    let now := put known i true
    let check := screened B R i (tests now i clips)
    (dom i).all fun x =>
      if check x.part then tight B dom clips done is now (put R i x) else true

theorem tight_eq (B : Board β) (dom : Palette) (clips : Clips) (done : Values → Bool)
    (seq : List Slot) (known : Known) (R : Values) :
    tight B dom clips done seq known R = fast B dom clips done seq known R := by
  induction seq generalizing known R with
  | nil => rfl
  | cons i is ih =>
    rw [tight,fast]
    simp only [screened_eq,ih]

def tightRun (B : Board β) (d : Palette) (clips : Clips) (done : Values → Bool)
    (count salt group : Nat) : List Slot → Nat → Known → Values → Bool
  | [], _, known, R => everySlot.all known && done R
  | i :: is, depth, known, R =>
    let now := put known i true
    let check := screened B R i (tests now i clips)
    match depth with
    | 0 => (d i).all fun x =>
      if shard count salt x == group && check x.part then
        tight B d clips done is now (put R i x) else true
    | k+1 => (d i).all fun x =>
      if check x.part then
        tightRun B d clips done count salt group is k now (put R i x) else true

theorem tightRun_eq (B : Board β) (d : Palette) (clips : Clips) (done : Values → Bool)
    (count salt group : Nat) (seq : List Slot) (depth : Nat) (known : Known) (R : Values) :
    tightRun B d clips done count salt group seq depth known R =
    smallRun B d clips done count salt group seq depth known R := by
  induction seq generalizing depth known R with
  | nil => rfl
  | cons i is ih =>
    cases depth <;> rw [tightRun,smallRun] <;> simp only [screened_eq,tight_eq,ih]

def tightBranch (E : Machine β) (I : Instance β) (i : Nat)
    (seq : List Slot) (close : GoalCheck) (depth count salt group : Nat) : Bool :=
  let live := liveOf i
  let d := palette E.B (E.options I) live
  let rows := compiled E.B live I.pats
  let clips := lines rows
  if everySlot.any (fun j => (d j).isEmpty) then true
  else clips.all (fun u => decide (space d u ≤ E.k)) &&
    (if passes E.B (initial d) (clips.flatMap (fun s =>
      if s.all (visible (single d)) then [s] else [])) then
      tightRun E.B d clips (close live rows) count salt group seq depth (single d) (initial d)
    else true)

def masked (x depth count salt g : Nat) : Bool :=
  tightBranch binaryMachine (roots[x/16]?.getD (initialShort 0)) (x%16)
    (order (Data.catalog.size+x/16) (x%16))
    (replyCheck BinaryReplies.chart binaryMachine (follow Data.catalog)) depth count salt g

theorem masked_eq (x depth count salt : Nat) :
    masked x depth count salt = smallInitial x depth count salt := by
  funext g
  simp only [masked,smallInitial,tightBranch,smallBranch,tightRun_eq]

def tightStart (E : Machine β) (I : Instance β) (i : Nat)
    (seq : List Slot) (close : GoalCheck) : Bool :=
  let live := liveOf i
  let d := palette E.B (E.options I) live
  let rows := compiled E.B live I.pats
  let clips := lines rows
  if everySlot.any (fun j => (d j).isEmpty) then true
  else clips.all (fun u => decide (space d u ≤ E.k)) &&
    (if passes E.B (initial d) (clips.flatMap (fun s =>
      if s.all (visible (single d)) then [s] else [])) then
    tight E.B d clips (close live rows) seq (single d) (initial d)
    else true)

def start (x : Nat) : Bool :=
  tightStart binaryMachine (roots[x/16]?.getD (initialShort 0)) (x%16)
    (order (Data.catalog.size+x/16) (x%16))
    (replyCheck BinaryReplies.chart binaryMachine (follow Data.catalog))

theorem start_eq : start = flatInitial := by
  funext x
  simp only [start,flatInitial,initialTest,tightStart,fastBranch,tight_eq]

#print axioms start_eq
#print axioms masked_eq

end FormulaAvoidability.B5.Marked.Filter
