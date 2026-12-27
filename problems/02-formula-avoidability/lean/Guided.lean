import Blocks

/-!
A compact instruction stream for the search. Move to all children of a
node, or provide an explicit interval of assigned pieces that has no
possible placement. The checker tests the interval itself. Incorrect
offsets, skips or child counts cannot hide a genuine assignment.
-/

namespace FormulaAvoidability.B5.Marked.Guide

open Descent

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def branchAll (f : α → Nat → Bool) : List α → Nat → Bool
  | [], _ => true
  | x :: xs, z => f x (z >>> 24) && branchAll f xs (z >>> (24 + z % 16777216))

theorem branchAll.covers {f : α → Nat → Bool} {xs : List α} {z : Nat}
    (ok : branchAll f xs z = true) {x : α} (mem : x ∈ xs) : ∃ n, f x n = true := by
  induction xs generalizing z with
  | nil => contradiction
  | cons y ys ih =>
    rw [branchAll,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,ok.1⟩
    · exact ih ok.2 rest

def blocked (B : Board β) (clips : Clips) (known : Known) (R : Values) (z : Nat) : Bool :=
  match clips[(z >>> 1) % 32]? with
  | none => false
  | some s =>
    let t := (s.drop ((z >>> 6) % 32)).take ((z >>> 11) % 32)
    t.all (visible known) && (run B R t).mask == 0

variable {B : Board β} {R R' : Values} {clips : Clips} {known : Known}
    {d : Palette} {seq : List Slot} {done : Values → Bool} {z : Nat}

private theorem not_blocked
    (placed : ∀ s ∈ clips, Placed B R s) (agrees : ∀ i, known i = true → R i = R' i)
    (h : blocked B clips known R' z = true) : False := by
  unfold blocked at h
  split at h
  · contradiction
  · rename_i s found
    let k := (z >>> 6) % 32
    let n := (z >>> 11) % 32
    let t := (s.drop k).take n
    have sub : t <:+: s :=
      (List.take_prefix n (s.drop k)).isInfix.trans (List.drop_suffix k s).isInfix
    obtain ⟨all,nz⟩ := Bool.and_eq_true_iff.mp h
    have act := ((placed s (List.mem_of_getElem? found)).clip sub).congr
      agrees (List.all_eq_true.mp all)
    exact (bne_iff_ne.mp act.nonzero) (eq_of_beq nz)

def putAt (f : Slot → α) (i : Slot) (x : α) (j : Slot) : α :=
  cond (j.1.val == i.1.val && j.2 == i.2) x (f j)

private theorem putAt_eq (f : Slot → α) (i : Slot) (x : α) : putAt f i x = put f i x := by
  funext j
  by_cases h : j = i
  · simp [h,putAt,put]
  · have different : (j.1.val == i.1.val && j.2 == i.2) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp eq
      exact h (Prod.ext (Fin.ext (eq_of_beq a)) (eq_of_beq b))
    simp [putAt,put,h,different]

def filled : List Slot → Known → Bool
  | [], here => everySlot.all here
  | i::is, here => filled is (put here i true)

def walk (B : Board β) (d : Palette) (clips : Clips) (done : Values → Bool) :
    List Slot → Known → Values → Nat → Bool
  | [], known, R, z =>
    if z % 2 == 1 then blocked B clips known R z
    else done R
  | i :: is, known, R, z =>
    if z % 2 == 1 then blocked B clips known R z
    else branchAll (fun x => walk B d clips done is (putAt known i true) (putAt R i x))
      (d i) (z >>> 1)

theorem walk_sound (mem : Belongs R d)
    (placed : ∀ s ∈ clips, Placed B R s) (agrees : ∀ i, known i = true → R i = R' i)
    (full : filled seq known = true)
    (ok : walk B d clips done seq known R' z = true) : done R = true := by
  induction seq generalizing known R' z with
  | nil =>
    rw [walk] at ok
    split at ok
    · exact (not_blocked placed agrees ok).elim
    · have all : everySlot.all known = true := full
      have eq : R = R' := funext fun i => agrees i (List.all_eq_true.mp all _ (every_slot i))
      rw [eq]; exact ok
  | cons i is ih =>
    rw [walk] at ok
    split at ok
    · exact (not_blocked placed agrees ok).elim
    · obtain ⟨more,next⟩ := branchAll.covers ok (mem i)
      simp only [putAt_eq] at next
      exact ih (fun j h => by
        by_cases e : j = i
        · simp [put,e]
        · exact (agrees j (by simpa [put,e] using h)).trans (by simp [put,e])) full next

theorem initial_agrees (mem : Belongs R d) (i : Slot) (one : single d i = true) :
    R i = initial d i := by
  have member := mem i
  simp only [single,beq_iff_eq] at one
  unfold initial
  cases eq : d i with
  | nil => simp [eq] at member
  | cons x s =>
    simp [eq] at one
    simpa [eq,one] using member

/-- Once all slots of a strip have been chosen, its mask has survived. -/
def Held (B : Board β) (R : Values) (clips : Clips) (known : Known) : Prop :=
  ∀ s ∈ clips, (∀ a ∈ s, visible known a = true) → Placed B R s

private theorem placed_of_nonzero {s : List Part} (h : (run B R s).mask != 0) :
    Placed B R s := by
  apply Classical.byContradiction
  intro no
  apply bne_iff_ne.mp h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  exact Bool.eq_false_iff.mpr (fun yes => no ⟨k,yes⟩)

private theorem entire_strip {i : Slot} {s : List Part}
    (all : ∀ a ∈ s, visible known a = true) (used : Sum.inr i ∈ s) :
    s ∈ sweep known i true s := by
  cases s with
  | nil => contradiction
  | cons a s =>
    have yes := all a List.mem_cons_self
    have has : (a::s).any (mentions i) = true :=
      List.any_eq_true.mpr ⟨_,used,beq_self_eq_true _⟩
    have take_all (xs : List Part) (h : ∀ b ∈ xs, visible known b = true) :
        xs.takeWhile (visible known) = xs := by
      induction xs with
      | nil => rfl
      | cons b xs ih =>
        rw [List.takeWhile_cons_of_pos (h b List.mem_cons_self)]
        rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    have eq := take_all s (fun b hb => all b (List.mem_cons_of_mem _ hb))
    rw [sweep]
    simp only [yes,↓reduceIte,eq,has,List.mem_cons_self]

private theorem Held.step {i : Slot} {x : Event} (before : Held B R clips known)
    (checks : passes B (put R i x) (tests (put known i true) i clips) = true) :
    Held B (put R i x) clips (put known i true) := by
  intro s hs available
  by_cases used : Sum.inr i ∈ s
  · have part : s ∈ tests (put known i true) i clips :=
      List.mem_flatMap.mpr ⟨s,hs,entire_strip available used⟩
    exact placed_of_nonzero (List.all_eq_true.mp checks _ part)
  have stable (j : Slot) (h : Sum.inr j ∈ s) : j ≠ i := by
    intro same
    exact used (by rwa [←same])
  have already : ∀ a ∈ s, visible known a = true := by
    intro a ha
    cases a with
    | inl => rfl
    | inr j => simpa [visible,put,stable j ha] using available _ ha
  apply (before s hs already).congr (known:=fun j => j != i)
  · intro j hj
    simp [put,bne_iff_ne.mp hj]
  · intro a ha
    cases a with
    | inl => rfl
    | inr j => exact bne_iff_ne.mpr (stable j ha)

private theorem accepted (ok : ∀ T, Belongs T d → (∀ s ∈ clips, Placed B T s) → done T = true)
    (mem : Belongs R d) (prev : Held B R clips known) (endOK : filled seq known = true) :
    explore B d clips done seq known R = true := by
  induction seq generalizing R known with
  | nil =>
    have all : everySlot.all known = true := endOK
    rw [explore,Bool.and_eq_true]
    refine ⟨all,ok _ mem ?_⟩
    intro s hs
    apply prev s hs
    intro a _
    cases a with
    | inl => rfl
    | inr i => exact List.all_eq_true.mp all i (every_slot i)
  | cons i is ih =>
    rw [explore]
    apply List.all_eq_true.mpr
    intro x hx
    dsimp only
    split
    · rename_i passed
      refine ih ?_ (prev.step passed) endOK
      intro j
      by_cases eq : j = i
      · simpa [put,eq] using hx
      · simpa [put,eq] using mem j
    · rfl

/-- The initial fixed slots can already obstruct an entire strip. -/
def obstructed (B : Board β) (clips : Clips) (known : Known) (R : Values) (z : Nat) : Bool :=
  match clips[(z >>> 1) % 32]? with
  | none => false
  | some s => s.all (visible known) && (run B R s).mask == 0

private theorem Held.no_obstruction (h : Held B R clips known)
    (blocked : obstructed B clips known R z = true) : False := by
  unfold obstructed at blocked
  split at blocked
  · contradiction
  · rename_i s hs
    obtain ⟨all,nz⟩ := Bool.and_eq_true_iff.mp blocked
    exact (bne_iff_ne.mp (h s (List.mem_of_getElem? hs)
      (List.all_eq_true.mp all)).nonzero) (eq_of_beq nz)

/-- For the five-letter source, any one gap uses at most three symbols
per occurrence of a variable. A live variable contributes a descriptor
on each side of a cut, in two different gaps. -/
def cost : Pattern Letter → Nat
  | [] => 0
  | .inl _ :: t => 3 + cost t
  | .inr _ :: t => 1 + cost t

private def Narrow (D : Domain) : Prop :=
  maxSpan D.frozen ≤ 3 ∧ maxSpan D.first ≤ 3 ∧ maxSpan D.last ≤ 3

private instance (D : Domain) : Decidable (Narrow D) := by
  unfold Narrow
  infer_instance

private theorem narrow (j : Nat) (v : Variable) :
    Narrow (sourceMachine.options (Data.catalog.goal j) v) := by
  have pairs : ∀ a b : Letter, Narrow (SourceOptions.table (pinned a b)) := by
    decide +kernel
  have other : Narrow (SourceOptions.table blankGuard) := by decide +kernel
  rw [Machine.options]
  split
  · rw [Catalog.goal]
    split
    · exact other
    · exact pairs _ _
  · decide +kernel

private theorem slot_bound (j i : Nat) (k : Slot) :
    maxSpan (palette sourceMachine.B (sourceMachine.options (Data.catalog.goal j))
      (liveOf i) k) ≤ 3 := by
  have small := narrow j k.1
  unfold palette
  split
  · split
    · exact small.2.2
    · exact small.2.1
  · split
    · decide +kernel
    · exact small.1

private def Fits (dom : Palette) (r : Row Part) (n : Nat) : Prop :=
  ∀ s ∈ r.clips, space dom s ≤ n

private theorem prepend {dom : Palette} {r : Row Part} {a : Part} {n k : Nat}
    (old : Fits dom r n) (extra : ∀ t, space dom (a :: t) ≤ k + space dom t) :
    Fits dom (r.consText [a]) (k + n) := by
  intro s hs
  cases r with
  | last t =>
    change s ∈ [a :: t] at hs
    rw [List.mem_singleton] at hs
    subst s
    exact Nat.le_trans (extra t) (Nat.add_le_add_left (old t List.mem_cons_self) k)
  | step t v rest =>
    change s ∈ (a :: t) :: rest.clips at hs
    rcases List.mem_cons.mp hs with rfl | more
    · exact Nat.le_trans (extra t) (Nat.add_le_add_left (old t List.mem_cons_self) k)
    · exact Nat.le_trans (old s (List.mem_cons_of_mem _ more)) (Nat.le_add_left _ _)

private theorem fits_compile {dom : Palette} (live : Vars)
    (bound : ∀ k, maxSpan (dom k) ≤ 3) (p : Pattern Letter) :
    Fits dom (compile sourceMachine.B live p) (cost p) := by
  induction p with
  | nil =>
    intro s hs
    change s ∈ [[]] at hs
    rw [List.mem_singleton] at hs
    subst s
    exact Nat.le_refl _
  | cons a p ih =>
    cases a with
    | inr x =>
      rw [compile,cost]
      exact prepend ih (fun _ => Nat.le_refl _)
    | inl v =>
      have add (k : Slot) (t : List Part) :
          space dom (.inr k :: t) ≤ 3 + space dom t := Nat.add_le_add_right (bound k) _
      rw [compile,cost]
      split
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | more
        · exact Nat.le_trans (bound (v,false)) (Nat.le_add_right _ _)
        · exact prepend ih (add (v,true)) s more
      · exact prepend ih (add (v,false))

def widths (j : Nat) : Bool :=
  (Data.catalog.goal j).pats.all (fun p => decide (cost p ≤ sourceMachine.k))

private theorem widths_ok {j : Nat} (h : widths j = true) (i : Nat) :
    (lines (compiled sourceMachine.B (liveOf i) (Data.catalog.goal j).pats)).all
      (fun s => decide (space (palette sourceMachine.B
        (sourceMachine.options (Data.catalog.goal j)) (liveOf i)) s ≤ sourceMachine.k)) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact decide_eq_true (Nat.le_trans (fits_compile (liveOf i) (slot_bound j i) p s mem)
    (of_decide_eq_true (List.all_eq_true.mp h p hp)))

def guided (E : Machine β) (I : Instance β) (keys : Nat → List Slot) (close : GoalCheck)
    (i z : Nat) : Bool :=
  let live := liveOf i
  let dom := palette E.B (E.options I) live
  let rows := compiled E.B live I.pats
  let clips := lines rows
  (if z % 2 == 1 then obstructed E.B clips (single dom) (initial dom) z
    else filled (keys i) (single dom) &&
      walk E.B dom clips (close live rows) (keys i) (single dom) (initial dom) z)

theorem guided_ok {E : Machine β} {I : Instance β} {keys : Nat → List Slot}
    {close : GoalCheck} {i : Nat}
    (fits : (lines (compiled E.B (liveOf i) I.pats)).all
      (fun s => decide (space (palette E.B (E.options I) (liveOf i)) s ≤ E.k)) = true)
    (ok : guided E I keys close i z = true) :
    fastBranch E I i (keys i) close = true := by
  unfold guided at ok
  unfold fastBranch
  dsimp only at ok ⊢
  split
  · rfl
  · rename_i ready
    have progress := ok
    refine Bool.and_eq_true_iff.mpr ⟨fits,?_⟩
    split
    · rename_i active
      let D := palette E.B (E.options I) (liveOf i)
      let lines' := lines (compiled E.B (liveOf i) I.pats)
      have initialHeld : Held E.B (initial D) lines' (single D) := by
        intro s hs known
        let subset := lines'.flatMap (fun a =>
          if a.all (visible (single D)) then [a] else [])
        have mem : s ∈ subset := List.mem_flatMap.mpr ⟨s,hs,by
          rw [if_pos (List.all_eq_true.mpr known)]
          exact List.mem_cons_self⟩
        exact placed_of_nonzero (List.all_eq_true.mp active _ mem)
      split at progress
      · exact (initialHeld.no_obstruction progress).elim
      · obtain ⟨full,path⟩ := Bool.and_eq_true_iff.mp progress
        rw [fast_eq]
        refine accepted ?_ ?_ initialHeld full
        · intro T ht evidence
          exact walk_sound ht evidence (initial_agrees ht) full path
        · intro j
          have has : D j ≠ [] := by
            intro empty
            exact ready (List.any_eq_true.mpr ⟨j,every_slot j,by
              change (D j).isEmpty = true
              rw [empty];rfl⟩)
          change initial D j ∈ D j
          unfold initial
          cases eq : D j with
          | nil => exact (has eq).elim
          | cons => exact List.mem_cons_self
    · rfl

def sourceCheck (j z : Nat) : Bool :=
  let goal := Data.catalog.goal j
  shortBase goal && widths j &&
    branchAll (guided sourceMachine goal (order j)
      (replyCheck SourceReplies.chart sourceMachine (follow Data.catalog)))
      (shapes (sourceMachine.options goal)) z

theorem source_ok {j : Nat} (ok : sourceCheck j z = true) : sourceTest j = true := by
  obtain ⟨first,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨base,width⟩ := Bool.and_eq_true_iff.mp first
  refine Bool.and_eq_true_iff.mpr ⟨base,List.all_eq_true.mpr ?_⟩
  intro i hi
  obtain ⟨n,h⟩ := branchAll.covers test hi
  exact guided_ok (widths_ok width i) h

def rangeTest (start : Nat) (guides : List Nat) : Bool :=
  (List.range guides.length).all fun i => sourceCheck (start+i) (guides[i]?.getD 0)

theorem range_ok (start : Nat) (guides : List Nat) (ok : rangeTest start guides = true) :
    Checked sourceTest start guides.length := by
  exact List.all_eq_true.mpr fun i hi => source_ok (List.all_eq_true.mp ok i hi)

theorem rangeExact (start size : Nat) (guides : List Nat)
    (width : guides.length = size) (ok : rangeTest start guides = true) :
    Checked sourceTest start size := by
  subst size
  exact range_ok start guides ok

#print axioms rangeExact

end FormulaAvoidability.B5.Marked.Guide
