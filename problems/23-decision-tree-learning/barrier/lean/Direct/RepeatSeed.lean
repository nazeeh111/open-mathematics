import Barrier.Cube

/-!
# Isolating one occurrence of a question

An occurrence is a node in an ordinary decision tree. Even when the two
children are equal trees, their occurrences are distinguished by the side
taken. To distinguish a particular occurrence of j, keep an earlier answer
exactly when the discarded child also contains a question about j.

In a fresh tree these retained answers have distinct coordinates. A bound
of h on their number gives at most 2^h occurrences per coordinate.
-/

open Finset UniformBarrier

namespace Direct.Repetition.Seed

abbrev DT (I : Type) := UniformBarrier.Tree I

variable {I : Type} {j i : I} {t : DT I} {x : Input I} {h : ℕ}

/-- A question at the root or in one of the two children. -/
inductive Occ (j : I) : DT I → Type where
  | root (l r : DT I) : Occ j (.ask j l r)
  | left (i : I) {l : DT I} (r : DT I) (v : Occ j l) : Occ j (.ask i l r)
  | right (i : I) (l : DT I) {r : DT I} (v : Occ j r) : Occ j (.ask i l r)

variable [DecidableEq I]

/-- Count the internal nodes labelled j, including every copy. -/
def count (j : I) : DT I → ℕ
  | .leaf _ => 0
  | .ask i l r => (if i = j then 1 else 0) + count j l + count j r

def Fresh : DT I → Prop
  | .leaf _ => True
  | .ask i l r => count i l = 0 ∧ count i r = 0 ∧ Fresh l ∧ Fresh r

theorem Occ.positive (v : Occ j t) : 0 < count j t := by
  induction v with
  | root => simp [count]
  | left | right => rw [count]; omega

theorem exists_occ (pos : 0 < count j t) : Nonempty (Occ j t) := by
  induction t with
  | leaf => simp [count] at pos
  | ask i l r ihl ihr =>
    by_cases eq : i = j
    · subst i
      exact ⟨.root l r⟩
    rw [count,if_neg eq] at pos
    by_cases low : 0 < count j l
    · obtain ⟨v⟩ := ihl low
      exact ⟨.left i r v⟩
    obtain ⟨v⟩ := ihr (by omega)
    exact ⟨.right i l v⟩

abbrev Face (I : Type) := Finset (I × Bool)

def Fits (A : Face I) (x : Input I) : Prop := ∀ p ∈ A, x p.1 = p.2

def Free (j : I) (A : Face I) : Prop := ∀ b, (j,b) ∉ A

/-- All answers on the path, stopping just before the question at v. -/
def Occ.path : {t : DT I} → Occ j t → Face I
  | _, .root _ _ => ∅
  | _, .left i _ v => insert (i,false) v.path
  | _, .right i _ v => insert (i,true) v.path

/-- Retain exactly the answers where the path to a j node could fork. -/
def Occ.isolator : {t : DT I} → Occ j t → Face I
  | _, .root _ _ => ∅
  | _, .left i r v =>
    if count j r = 0 then v.isolator else insert (i,false) v.isolator
  | _, .right i l v =>
    if count j l = 0 then v.isolator else insert (i,true) v.isolator

theorem Occ.subset (v : Occ j t) : v.isolator ⊆ v.path := by
  induction v with
  | root => exact Subset.rfl
  | left _ _ _ ih | right _ _ _ ih =>
    rw [isolator,path]
    split
    · exact ih.trans (subset_insert _ _)
    · exact insert_subset_insert _ ih

theorem Occ.absent (v : Occ j t) (zero : count i t = 0) : i ≠ j ∧ Free i v.path := by
  induction v with
  | root =>
    have ne : i ≠ j := by rintro rfl; simp [count] at zero
    exact ⟨ne,by simp [Free,path]⟩
  | left k _ _ ih | right k _ _ ih =>
    have ne : i ≠ k := by rintro rfl; simp [count] at zero
    rw [count] at zero
    obtain ⟨diff,free⟩ := ih (by omega)
    exact ⟨diff,fun b => by simp [path,ne,free b]⟩

theorem Occ.free (v : Occ j t) (fr : Fresh t) : Free j v.path := by
  induction v with
  | root => simp [Free,path]
  | left i r v ih =>
    rw [Fresh] at fr
    have ne := (v.absent fr.1).1.symm
    exact fun b => by simp [path,ne,ih fr.2.2.1 b]
  | right i l v ih =>
    rw [Fresh] at fr
    have ne := (v.absent fr.2.1).1.symm
    exact fun b => by simp [path,ne,ih fr.2.2.2 b]

theorem fits_insert {A : Face I} {b : Bool} :
    Fits (insert (i,b) A) x ↔ x i = b ∧ Fits A x := by
  simp [Fits]

theorem Fits.extend {A : Face I} (ok : Fits A x) (free : Free i A) (b : Bool) :
    Fits (insert (i,b) A) (Function.update x i b) := by
  refine fits_insert.mpr ⟨by simp, ?_⟩
  rintro ⟨k,a⟩ ha
  have ne : k ≠ i := by rintro rfl; exact free a ha
  simpa [ne] using ok (k,a) ha

/-- Every node in a fresh tree is reachable, including redundant questions. -/
theorem Occ.reachable (v : Occ j t) (fr : Fresh t) : ∃ x, Fits v.path x := by
  induction v with
  | root => exact ⟨fun _ => false, by simp [Fits,path]⟩
  | left i r v ih =>
    rw [Fresh] at fr
    obtain ⟨x,hx⟩ := ih fr.2.2.1
    exact ⟨_,hx.extend (v.absent fr.1).2 false⟩
  | right i l v ih =>
    rw [Fresh] at fr
    obtain ⟨x,hx⟩ := ih fr.2.2.2
    exact ⟨_,hx.extend (v.absent fr.2.1).2 true⟩

theorem Fits.drop {A : Face I} {b : Bool} {d : ℕ}
    (ok : Fits (if d = 0 then A else insert (i,b) A) x) : Fits A x := by
  split at ok
  · exact ok
  · exact (fits_insert.mp ok).2

/-- The isolators of two distinct occurrences are incompatible. -/
theorem Occ.unique (v w : Occ j t) (fr : Fresh t)
    (pins : Fits v.isolator x) (other : Fits w.isolator x) : v = w := by
  induction v with
  | root l r =>
    rw [Fresh] at fr
    cases w with
    | root => rfl
    | left _ _ w => exact (w.positive.ne' fr.1).elim
    | right _ _ w => exact (w.positive.ne' fr.2.1).elim
  | left i r v ih =>
    rw [Fresh] at fr
    rw [isolator] at pins
    cases w with
    | root => exact (v.positive.ne' fr.1).elim
    | left _ _ w =>
      rw [isolator] at other
      exact congrArg (Occ.left i r) (ih w fr.2.2.1 pins.drop other.drop)
    | right _ _ w =>
      rw [if_neg w.positive.ne'] at pins
      rw [isolator,if_neg v.positive.ne'] at other
      exact Bool.false_ne_true ((fits_insert.mp pins).1.symm.trans
        (fits_insert.mp other).1) |>.elim
  | right i l v ih =>
    rw [Fresh] at fr
    rw [isolator] at pins
    cases w with
    | root => exact (v.positive.ne' fr.2.1).elim
    | left _ _ w =>
      rw [if_neg w.positive.ne'] at pins
      rw [isolator,if_neg v.positive.ne'] at other
      exact Bool.false_ne_true ((fits_insert.mp other).1.symm.trans
        (fits_insert.mp pins).1) |>.elim
    | right _ _ w =>
      rw [isolator] at other
      exact congrArg (Occ.right i l) (ih w fr.2.2.2 pins.drop other.drop)

/-- If the word reaches any occurrence of j and fits the isolator of v,
the occurrence it reaches is v itself. -/
theorem Occ.isolates (v w : Occ j t) (fr : Fresh t)
    (pins : Fits v.isolator x) (reach : Fits w.path x) : v = w :=
  v.unique w fr pins fun p hp => reach p (w.subset hp)

/-- Whenever j occurs, its isolators partition the entire cube, including
words whose evaluations never test j. -/
theorem isolator_partition (fr : Fresh t) (pos : 0 < count j t) (x : Input I) :
    ∃! v : Occ j t, Fits v.isolator x := by
  suffices ∃ v : Occ j t, Fits v.isolator x by
    obtain ⟨v,ok⟩ := this
    exact ⟨v,ok,fun w hw => w.unique v fr hw ok⟩
  clear fr
  induction t with
  | leaf => simp [count] at pos
  | ask i l r ihl ihr =>
    by_cases eq : i = j
    · subst i
      exact ⟨.root l r,by simp [Fits,Occ.isolator]⟩
    rw [count,if_neg eq] at pos
    by_cases low : count j l = 0
    · obtain ⟨v,ok⟩ := ihr (by omega)
      exact ⟨.right i l v,by simpa [Occ.isolator,low] using ok⟩
    by_cases high : count j r = 0
    · obtain ⟨v,ok⟩ := ihl (by omega)
      exact ⟨.left i r v,by simpa [Occ.isolator,high] using ok⟩
    cases answer : x i with
    | false =>
      obtain ⟨v,ok⟩ := ihl (Nat.pos_of_ne_zero low)
      exact ⟨.left i r v,by rw [Occ.isolator,if_neg high]; exact fits_insert.mpr ⟨answer,ok⟩⟩
    | true =>
      obtain ⟨v,ok⟩ := ihr (Nat.pos_of_ne_zero high)
      exact ⟨.right i l v,by rw [Occ.isolator,if_neg low]; exact fits_insert.mpr ⟨answer,ok⟩⟩

/-- Each retained answer accounts for a disjoint sibling containing j. -/
theorem Occ.card_lt_count (v : Occ j t) : v.isolator.card < count j t := by
  induction v with
  | root => simp [isolator,count]
  | left i r v ih =>
    rw [isolator,count]
    have := card_insert_le (i,false) v.isolator
    split <;> omega
  | right i l v ih =>
    rw [isolator,count]
    have := card_insert_le (i,true) v.isolator
    split <;> omega

/-- Freshness ensures that adding a fork adds one new pin. -/
theorem Occ.new_pin (v : Occ j t) (zero : count i t = 0) (b : Bool) :
    (insert (i,b) v.isolator).card = v.isolator.card + 1 :=
  card_insert_of_not_mem fun mem => (v.absent zero).2 b (v.subset mem)

/-- Suppress every side with no j nodes. A genuine split consumes one
unit of the bound in each of its children. -/
theorem count_le_pow (fr : Fresh t) (limit : ∀ v : Occ j t, v.isolator.card ≤ h) :
    count j t ≤ 2 ^ h := by
  induction t generalizing h with
  | leaf => simp [count]
  | ask i l r ihl ihr =>
    rw [Fresh] at fr
    rw [count]
    by_cases eq : i = j
    · subst i
      simpa [fr.1,fr.2.1] using (Nat.one_le_pow h 2 (by decide))
    rw [if_neg eq,zero_add]
    by_cases low : count j l = 0
    · rw [low,zero_add]
      apply ihr fr.2.2.2
      intro v
      simpa [Occ.isolator,low] using limit (.right i l v)
    by_cases high : count j r = 0
    · rw [high,add_zero]
      apply ihl fr.2.2.1
      intro v
      simpa [Occ.isolator,high] using limit (.left i r v)
    have left (v : Occ j l) : v.isolator.card + 1 ≤ h := by
      simpa only [Occ.isolator,if_neg high,v.new_pin fr.1] using limit (.left i r v)
    have right (v : Occ j r) : v.isolator.card + 1 ≤ h := by
      simpa only [Occ.isolator,if_neg low,v.new_pin fr.2.1] using limit (.right i l v)
    cases h with
    | zero =>
      obtain ⟨v⟩ := exists_occ (Nat.pos_of_ne_zero low)
      exact (Nat.not_succ_le_zero _ (left v)).elim
    | succ d =>
      rw [pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ihl fr.2.2.1 fun v => Nat.le_of_succ_le_succ (left v))
        (ihr fr.2.2.2 fun v => Nat.le_of_succ_le_succ (right v))

variable [Fintype I]

/-- Every earlier pin has a different position, and j is still free. -/
theorem Occ.path_lt_dim (v : Occ j t) (fr : Fresh t) :
    v.path.card < Fintype.card I := by
  obtain ⟨x,ok⟩ := v.reachable fr
  have inj : Set.InjOn Prod.fst (v.path : Set (I × Bool)) := by
    intro p hp q hq eq
    exact Prod.ext eq ((ok p hp).symm.trans ((congrArg x eq).trans (ok q hq)))
  have proper : v.path.image Prod.fst ⊂ (univ : Finset I) := by
    refine ⟨subset_univ _,fun all => ?_⟩
    obtain ⟨⟨k,b⟩,mem,eq⟩ := mem_image.mp (all (mem_univ j))
    change k = j at eq
    subst k
    exact v.free fr b mem
  simpa only [card_image_of_injOn inj,card_univ] using card_lt_card proper

theorem leaves_eq (t : DT I) : t.leaves = (∑ j, count j t) + 1 := by
  induction t with
  | leaf => simp [UniformBarrier.Tree.leaves,count]
  | ask i l r ihl ihr =>
    simp [UniformBarrier.Tree.leaves,ihl,ihr,count,sum_add_distrib]
    omega

theorem leaves_le (fr : Fresh t)
    (limit : ∀ j, ∀ v : Occ j t, v.isolator.card ≤ h) :
    t.leaves ≤ Fintype.card I * 2 ^ h + 1 := by
  rw [leaves_eq]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _j : I, 2 ^ h := sum_le_sum fun j _ => count_le_pow fr (limit j)
    _ = _ := by simp

end Direct.Repetition.Seed
