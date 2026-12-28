import Direct.ProbeCap

/-! A finite calculation for the YES program. Costs apply on
consistent inputs. A final truncation produces a binary decision
tree whose worst-case depth satisfies the same bound. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Guide

variable {I R A B : Type} {d e : ℕ}

inductive Ask (I A : Type) where
  | ret (a : A)
  | bit (i : I) (l r : Ask I A)

namespace Ask

def run (x : Input I) : Ask I A → A
  | .ret a => a
  | .bit i l r => if x i then run x r else run x l

def cost (x : Input I) : Ask I A → ℕ
  | .ret _ => 0
  | .bit i l r => (if x i then cost x r else cost x l) + 1

def bind (k : A → Ask I B) : Ask I A → Ask I B
  | .ret a => k a
  | .bit i l r => .bit i (bind k l) (bind k r)

def cut : ℕ → Ask I Bool → UniformBarrier.Tree I
  | _, .ret b => .leaf b
  | 0, .bit _ _ _ => .leaf false
  | n+1, .bit i l r => .ask i (cut n l) (cut n r)

theorem compose (k : A → Ask I B) (w : Ask I A) (x : Input I) :
    run x (bind k w) = run x (k (run x w)) ∧
    cost x (bind k w) = cost x w + cost x (k (run x w)) := by
  induction w
  · simp [run,cost,bind]
  rename_i i l r hl hr
  cases h : x i <;> simp [run,bind,cost,h,hl,hr,add_right_comm]

theorem output (w : Ask I Bool) (d : ℕ) :
    Direct.Probe.height (cut d w) ≤ d ∧ (cut d w).leaves ≤ 2^d ∧
    ∀ x, cost x w ≤ d → (cut d w).run x = run x w := by
  induction w generalizing d
  · simp [Direct.Probe.height,cut,UniformBarrier.Tree.leaves,UniformBarrier.Tree.run,run,Nat.one_le_two_pow]
  rename_i i l r hl hr
  cases d
  · simp [cost,cut,Direct.Probe.height,UniformBarrier.Tree.leaves]
  rename_i d
  obtain ⟨ld,ls,lv⟩ := hl d
  obtain ⟨rd,rs,rv⟩ := hr d
  simp only [cut,Direct.Probe.height,UniformBarrier.Tree.leaves,pow_succ]
  refine ⟨by omega,by omega,?_⟩
  intro x
  cases h : x i <;> simp [run,cost,h,UniformBarrier.Tree.run]
  · exact lv x
  exact rv x

end Ask

def Reads (f : Input I → A) (d : ℕ) :=
  ∃ w : Ask I A, ∀ x, w.run x = f x ∧ w.cost x ≤ d

theorem Reads.tree {f : Input I → Bool} (h : Reads f d) :
    Direct.Probe.Bounded f d (2^d) := by
  obtain ⟨w,ok⟩ := h
  obtain ⟨depth,size,answer⟩ := w.output d
  exact ⟨_,depth,size,funext (fun x => (answer x (ok x).2).trans (ok x).1)⟩

theorem Reads.const (a : A) (d : ℕ) : Reads (fun _ : Input I => a) d := by
  exact ⟨.ret a,fun x => ⟨rfl,Nat.zero_le _⟩⟩

theorem Reads.mono {f : Input I → A} (h : Reads f d) (le : d ≤ e) : Reads f e := by
  obtain ⟨w,ok⟩ := h
  exact ⟨w,fun x => ⟨(ok x).1,(ok x).2.trans le⟩⟩

theorem Reads.map {f : Input I → A} (h : Reads f d) (g : A → B) :
    Reads (fun x => g (f x)) d := by
  obtain ⟨w,ok⟩ := h
  let out := fun a => (Ask.ret (g a) : Ask I B)
  refine ⟨w.bind out,?_⟩
  intro x
  obtain ⟨v,c⟩ := Ask.compose out w x
  rw [v,c,(ok x).1]
  exact ⟨rfl,(ok x).2⟩

theorem Reads.thenRead {f : Input I → A} (h : Reads f d) (g : A → Input I → B)
    (more : ∀ a, Reads (g a) e) : Reads (fun x => g (f x) x) (d+e) := by
  obtain ⟨w,ok⟩ := h
  unfold Reads at more
  choose after run using more
  refine ⟨w.bind after,?_⟩
  intro x
  obtain ⟨v,c⟩ := Ask.compose after w x
  rw [v,c,(ok x).1]
  exact ⟨(run _ x).1,Nat.add_le_add (ok x).2 (run _ x).2⟩

theorem Reads.branch (i : I) {f g : Input I → A} (l : Reads f d) (r : Reads g d) :
    Reads (fun x => if x i then g x else f x) (d+1) := by
  obtain ⟨L,lok⟩ := l
  obtain ⟨R,rok⟩ := r
  refine ⟨.bit i L R,?_⟩
  intro x
  cases h : x i <;> simp [Ask.run,Ask.cost,h,lok x,rok x]

theorem collect (U : Finset R) (pick : R → Input I → Finset A)
    (cap : ∀ r, Reads (pick r) d) :
    Reads (fun x => U.biUnion (fun r => pick r x)) (U.card*d) := by
  induction U using Finset.induction_on
  · simpa using Reads.const (I := I) (∅ : Finset A) 0
  rename_i r U new ih
  have comp := (cap r).thenRead
    (fun C x => C ∪ U.biUnion (fun j => pick j x))
    (fun C => ih.map (fun S => C ∪ S))
  simpa only [biUnion_insert,card_insert_of_not_mem new,Nat.succ_mul,Nat.add_comm d] using comp

theorem Reads.nextSet {f : Input I → Finset R} (h : Reads f d)
    {p : ℕ} (size : ∀ x, (f x).card ≤ p) (g : Finset R → Input I → A)
    (more : ∀ S, S.card ≤ p → Reads (g S) e) :
    Reads (fun x => g (f x) x) (d+e) := by
  let safe := fun S : Finset R => if S.card ≤ p then S else ∅
  have bound : ∀ S, (safe S).card ≤ p := by intro S; unfold safe; split <;> simp_all
  have out := h.thenRead (fun S => g (safe S)) (fun S => more _ (bound S))
  simpa only [safe, if_pos (size _)] using out

variable {C : Type} [Fintype C]
    (evidence : Input I → A → R → Prop) (cluster : R → C)

def possible (U : Finset R) (x : Input I) (a : A) : Prop :=
  ∃ r ∈ U, evidence x a r

variable (rate : C → ℕ)

def bill (U : Finset R) := ∑ r ∈ U, rate (cluster r)

/-- Only pairs of rows in the actual cover must play. In the
application the cover has one row in each slot. -/
def Duels (U : Finset R) :=
  ∀ r ∈ U, ∀ s ∈ U, r ≠ s → cluster r = cluster s →
    ∃ fight : Input I → Bool, Reads fight (rate (cluster r)) ∧
    (∀ x, fight x = true → ∀ a, evidence x a r → evidence x a s) ∧
    (∀ x, fight x ≠ true → ∀ a, evidence x a s → evidence x a r)

omit [Fintype C] in
theorem erase_preserves {U : Finset R} {r s : R} (mem : s ∈ U) (ne : s ≠ r)
    (x : Input I) (wins : ∀ a, evidence x a r → evidence x a s) (a : A)
    (has : possible evidence U x a) :
    possible evidence (U.erase r) x a := by
  obtain ⟨k,hk,valid⟩ := has
  by_cases eq : k = r
  · subst k; exact ⟨s,mem_erase.mpr ⟨ne,mem⟩,wins a valid⟩
  exact ⟨k,mem_erase.mpr ⟨eq,hk⟩,valid⟩


theorem tournament (U : Finset R) (moves : Duels evidence cluster rate U) :
    ∃ keep : Input I → Finset R, Reads keep (bill cluster rate U) ∧
      (∀ x, (keep x).card ≤ Fintype.card C) ∧
      ∀ x a, possible evidence U x a → possible evidence (keep x) x a := by
  induction U using Finset.strongInductionOn
  rename_i U ih
  by_cases tiny : U.card ≤ Fintype.card C
  · exact ⟨_,Reads.const U _,fun _ => tiny,fun _ _ ok => ok⟩
  have dup : ¬ Set.InjOn cluster ↑U := by
    intro good
    exact tiny ((card_le_card_of_injOn cluster (t := univ) (fun _ _ => mem_univ _) good).trans card_univ.le)
  unfold Set.InjOn at dup
  push_neg at dup
  obtain ⟨r,hr,s,hs,same,ne⟩ := dup
  obtain ⟨fight,read,left,right⟩ := moves r hr s hs ne same
  have fewer := fun (i : R) (hi : i ∈ U) => ih _ (erase_ssubset hi)
    (fun a ha b hb => moves a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
  obtain ⟨l,lc,ls,lp⟩ := fewer r hr
  obtain ⟨w,wc,ws,wp⟩ := fewer s hs
  have cr : rate (cluster r) + bill cluster rate (U.erase r) = bill cluster rate U :=
    add_sum_erase U (fun x => rate (cluster x)) hr
  have cs : rate (cluster s) + bill cluster rate (U.erase s) = bill cluster rate U :=
    add_sum_erase U (fun x => rate (cluster x)) hs
  rw [← same] at cs
  have eq := Nat.add_left_cancel (cr.trans cs.symm)
  rw [← eq] at wc
  let step := fun (b : Bool) (x : Input I) => if b then l x else w x
  have can : ∀ b, Reads (step b) (bill cluster rate (U.erase r)) := by
    intro b; cases b; exact wc; exact lc
  have run := read.thenRead step can
  rw [cr] at run
  refine ⟨_,run,?_,?_⟩
  · intro x; unfold step; split; exact ls x; exact ws x
  intro x a ok
  unfold step
  split
  · rename_i hit; exact lp x a (erase_preserves evidence hs ne.symm x (left x hit) a ok)
  rename_i miss
  exact wp x a (erase_preserves evidence hr ne x (right x miss) a ok)

/-- A listed owner survives exactly if it is the unique marked
candidate in its block among the listed rows. Off-list markers
are tested only for the row returned by the final batch. -/
def uniqueIn {H : Type} (block : R → H) (S : Finset R) : Finset R :=
  S.filter fun r => ∀ u ∈ S, block u = block r → u = r

variable {H : Type} [Fintype H] (block : R → H) (marked : R → Input I → Bool)

def selected (x : Input I) (r : R) :=
  marked r x = true ∧ ∀ j, marked j x = true → block j = block r → j = r

def markedList (U : Finset R) (x : Input I) := U.filter fun r => marked r x = true

theorem marker_count (S : Finset R) : (uniqueIn block S).card ≤ Fintype.card H := by
  apply le_trans _ (card_univ (α := H)).le
  apply card_le_card_of_injOn block (fun _ _ => mem_univ _)
  intro u hu r hr same
  exact (mem_filter.mp hr).2 u (mem_filter.mp hu).1 same

omit [Fintype H] in
theorem retains (U : Finset R) {x : Input I} {r : R} (member : r ∈ U)
    (ok : selected block marked x r) :
    r ∈ uniqueIn block (markedList marked U x) := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨member,ok.1⟩,?_⟩
  intro j hj same
  exact ok.2 j (mem_filter.mp hj).2 same

theorem checkList (cap : ∀ r, Reads (marked r) d) (U : Finset R) :
    Reads (markedList marked U) (U.card*d) := by
  let part := fun r x => if marked r x then ({r} : Finset R) else ∅
  have can := collect U part (d := d) (fun r => (cap r).map (fun b => if b then ({r} : Finset R) else ∅))
  have eq : (fun x => U.biUnion fun r => part r x) = markedList marked U := by
    funext x
    ext r
    have mem : ∀ a, r ∈ part a x ↔ r = a ∧ marked a x = true := by
      intro a; cases h : marked a x <;> simp [part,h]
    simp only [mem_biUnion,mem,markedList,mem_filter]
    constructor
    · rintro ⟨a,ha,rfl,yes⟩; exact ⟨ha,yes⟩
    exact fun ok => ⟨r,ok.1,rfl,ok.2⟩
  exact eq ▸ can

/-- Cost to reach the first level. The second test of marker
uniqueness will be applied only to the eventual winner. -/
theorem shortlist (U : Finset R) (moves : Duels evidence cluster rate U)
    (owner : A → R) (ptr : R → Input I → Finset R)
    (single : ∀ r x, (ptr r x).card ≤ 1)
    (read : ∀ r, Reads (ptr r) d)
    (points : ∀ x a r, evidence x a r → owner a ∈ ptr r x)
    (mark : ∀ r, Reads (marked r) e) :
    ∃ rows : Input I → Finset R,
      Reads rows (bill cluster rate U + Fintype.card C*d + Fintype.card C*e) ∧
      (∀ x, (rows x).card ≤ Fintype.card H) ∧
      ∀ x a, possible evidence U x a → selected block marked x (owner a) →
        owner a ∈ rows x := by
  obtain ⟨keep,kRead,kBound,kLive⟩ := tournament evidence cluster rate U moves
  let names := fun x => (keep x).biUnion fun r => ptr r x
  have small : ∀ x, (names x).card ≤ Fintype.card C := by
    intro x
    refine (card_biUnion_le_card_mul _ _ 1 (fun r _ => single r x)).trans ?_
    simpa using kBound x
  have addresses : Reads names (bill cluster rate U + Fintype.card C*d) :=
    kRead.nextSet kBound (fun S y => S.biUnion fun r => ptr r y)
      (fun S size => (collect S ptr read).mono (Nat.mul_le_mul_right _ size))
  have found := addresses.nextSet small (fun S => markedList marked S)
    (fun S size => (checkList marked mark S).mono (Nat.mul_le_mul_right _ size))
  refine ⟨_,found.map (uniqueIn block),fun x => marker_count block _,?_⟩
  intro x a hit eligible
  obtain ⟨r,mem,ok⟩ := kLive x a hit
  exact retains block marked _ (mem_biUnion.mpr ⟨r,mem,points x a r ok⟩) eligible

/-- A list of successive tests. The indicated budget includes the
cost of asking each test on just the rows that reached it. -/
inductive Pipeline (I R : Type) : ℕ → ℕ → ℕ → (Input I → R → Prop) → Type
  | stop (p : ℕ) : Pipeline I R p p 0 (fun _ _ => True)
  | stage {p n d q e : ℕ} {later : Input I → R → Prop}
      (test : R → Input I → Bool)
      (can : ∀ r, Reads (test r) d)
      (cap : ∀ x S, (markedList test S x).card ≤ n)
      (rest : Pipeline I R n q e later) :
      Pipeline I R p q (p*d+e) (fun x r => test r x = true ∧ later x r)

theorem pipeline {p q : ℕ} {pass : Input I → R → Prop}
    (plan : Pipeline I R p q d pass) (S : Finset R) (small : S.card ≤ p) :
    Reads (fun x => S.filter (pass x)) d ∧ ∀ x, (S.filter (pass x)).card ≤ q := by
  induction plan generalizing S
  · simpa using And.intro (Reads.const (I := I) S 0) (show ∀ _ : Input I, S.card ≤ _ from fun _ => small)
  rename_i p n d q e later test can cap rest ih
  have part := (checkList test can S).mono (Nat.mul_le_mul_right d small)
  have follow := part.nextSet (fun x => cap x S) (fun T y => T.filter (later y))
    (e := e) (fun T n => (ih T n).1)
  have one : ∀ x, ((markedList test S x).filter (later x)).card ≤ q :=
    fun x => (ih _ (cap x S)).2 x
  constructor
  · convert follow using 2; ext r; simp [markedList,and_assoc]
  intro x
  convert one x using 2; ext r; simp [markedList,and_assoc]

/-- The last batch has at most one surviving owner. A final
verification of that owner takes a bounded number of bits.
In particular it may inspect markers outside the shortlist. -/
def confirms (owner : A → R) (passes : Input I → R → Prop)
    (test : R → Input I → Bool) :=
  ∀ r x, passes x r → (test r x = true ↔
    selected block marked x r ∧ ∃ a, owner a = r ∧ ∃ j, evidence x a j)

def answers (owner : A → R) (passes : Input I → R → Prop) (x : Input I) : Bool :=
  decide (∃ a, selected block marked x (owner a) ∧
        passes x (owner a) ∧ ∃ j, evidence x a j)

/-- The finite depth estimate before the final sign. The premises concern
the individual bit tests and the cover. They do not supply a tree for
the entire oracle. -/
theorem tree {b w : ℕ} (U : Finset R) (moves : Duels evidence cluster rate U)
    (owner : A → R) (ptr : R → Input I → Finset R)
    (single : ∀ r x, (ptr r x).card ≤ 1)
    (read : ∀ r, Reads (ptr r) d)
    (points : ∀ x a r, evidence x a r → owner a ∈ ptr r x)
    (mark : ∀ r, Reads (marked r) e)
    (cover : ∀ x a, (∃ j, evidence x a j) → possible evidence U x a)
    {passes : Input I → R → Prop}
    (plan : Pipeline I R (Fintype.card H) 1 b passes)
    (test : R → Input I → Bool) (cost : ∀ r, Reads (test r) w)
    (sound : confirms evidence block marked owner passes test) :
    let depth := bill cluster rate U + Fintype.card C*d + Fintype.card C*e + b + w
    Direct.Probe.Bounded (answers evidence block marked owner passes) depth (2^depth) := by
  obtain ⟨ls,start,small,keep⟩ := shortlist evidence cluster rate block marked U moves owner ptr
    single read points mark
  let last := fun x => (ls x).filter (passes x)
  have size : ∀ x, (last x).card ≤ 1 := fun x => (pipeline plan _ (small x)).2 x
  have before : Reads last (bill cluster rate U + Fintype.card C*d + Fintype.card C*e + b) :=
    start.nextSet small (fun S x => S.filter (passes x)) (fun S hs => (pipeline plan S hs).1)
  have final := before.nextSet size (fun S => markedList test S)
    (e := w) (fun S hs => (checkList test cost S).mono (by simpa using Nat.mul_le_mul_right w hs))
  let accept := fun x => decide (markedList test (last x) x).Nonempty
  have eq : accept = answers evidence block marked owner passes := by
    funext x
    unfold accept answers
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨hr,pos⟩ := mem_filter.mp h
      have live := (mem_filter.mp hr).2
      obtain ⟨unique,a,rfl,hit⟩ := (sound r x live).mp pos
      exact ⟨a,unique,live,hit⟩
    rintro ⟨a,unique,live,hit⟩
    have onList := keep x a (cover x a hit) unique
    exact ⟨owner a,mem_filter.mpr ⟨mem_filter.mpr ⟨onList,live⟩,
      (sound _ x live).mpr ⟨unique,a,rfl,hit⟩⟩⟩
  rw [← eq]
  exact (final.map (fun S => decide S.Nonempty)).tree

end Direct.Guide
