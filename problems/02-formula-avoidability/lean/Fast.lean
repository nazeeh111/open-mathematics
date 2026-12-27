import Branch

/-!
Partially specialize a search test to the entries already selected.
Only the mask of the next event changes between siblings.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

abbrev Probe := Piece → Nat

def probe (B : Board β) (R : Values) (v : Slot) : List Part → Probe
  | [] => fun _ => B.full
  | .inl u :: xs =>
    let tail := probe B R v xs
    fun x => u.mask &&& (tail x >>> u.span)
  | .inr i :: xs =>
    let tail := probe B R v xs
    if i = v then fun x => x.mask &&& (tail x >>> x.span)
    else
      let u := (R i).part
      fun x => u.mask &&& (tail x >>> u.span)

def sieve (B : Board β) (R : Values) (i : Slot) : Clips → Piece → Bool
  | [] => fun _ => true
  | s :: ss =>
    let a := probe B R i s
    let rest := sieve B R i ss
    fun x => a x != 0 && rest x

theorem probe_eq (B : Board β) (R : Values) (v : Slot) (x : Event) (s : List Part) :
    probe B R v s x.part = (run B (put R v x) s).mask := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | inl u =>
      rw [probe,run]
      simp only [ih,Piece.cat,atom]
    | inr j =>
      rw [probe,run]
      by_cases h : j = v <;> simp [h,put,Piece.cat,atom, ih]

theorem sieve_eq (B : Board β) (R : Values) (v : Slot) (x : Event) (c : Clips) :
    sieve B R v c x.part = passes B (put R v x) c := by
  induction c with
  | nil => rfl
  | cons s ss ih =>
    rw [sieve]
    simp only [probe_eq,ih,passes,List.all_cons]

def fast (B : Board β) (dom : Palette) (clips : Clips) (done : Values → Bool) :
    List Slot → Known → Values → Bool
  | [], known, R => everySlot.all known && done R
  | i :: is, known, R =>
    let now := put known i true
    let check := sieve B R i (tests now i clips)
    (dom i).all fun x =>
      if check x.part then fast B dom clips done is now (put R i x) else true

theorem fast_eq (B : Board β) (dom : Palette) (clips : Clips) (done : Values → Bool)
    (order : List Slot) (known : Known) (R : Values) :
    fast B dom clips done order known R = explore B dom clips done order known R := by
  induction order generalizing known R with
  | nil => rfl
  | cons i is ih =>
    rw [fast,explore]
    simp only [sieve_eq,ih]

def fastBranch (E : Machine β) (I : Instance β) (i : Nat)
    (seq : List Slot) (close : GoalCheck) : Bool :=
  let live := liveOf i
  let d := palette E.B (E.options I) live
  let rows := compiled E.B live I.pats
  let clips := lines rows
  if everySlot.any (fun j => (d j).isEmpty) then true
  else clips.all (fun u => decide (space d u ≤ E.k)) &&
    (if passes E.B (initial d) (clips.flatMap (fun s =>
      if s.all (visible (single d)) then [s] else [])) then
    fast E.B d clips (close live rows) seq (single d) (initial d)
    else true)

theorem fastBranch_eq (E : Machine β) (I : Instance β) (i : Nat)
    (seq : List Slot) (close : GoalCheck) :
    fastBranch E I i seq close = branch E I i seq close := by
  unfold fastBranch branch tryOrder
  simp only [fast_eq]
  split <;> simp_all

#print axioms fastBranch_eq

end FormulaAvoidability.B5.Marked
