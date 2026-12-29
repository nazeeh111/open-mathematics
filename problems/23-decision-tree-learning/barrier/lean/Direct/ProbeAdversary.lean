import Barrier.Cube

/-! Recovering one missing value of a Boolean junta. Every legal
query is a nonempty subset. A deterministic strategy may choose its
next query from all previous replies. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Erasure

inductive Plan (Q : Type) where
  | stop : Bool → Plan Q
  | ask : Q → (Bool → Plan Q) → Plan Q

namespace Plan
variable {Q : Type}

def cost : Plan Q → ℕ
  | .stop _ => 0
  | .ask _ next => 1 + max (cost (next false)) (cost (next true))

def run (f : Q → Bool) : Plan Q → Bool
  | .stop b => b
  | .ask x next => run f (next (f x))

end Plan

abbrev Question (U : Type) := {Y : Finset U // Y.Nonempty}
abbrev Map (U : Type) := Finset U → Bool

variable {U : Type} [DecidableEq U] {q : ℕ}
    {N P : Finset (Finset U)} {S T : Finset U}

def Junta (f : Map U) (q : ℕ) :=
  ∃ A : Finset U, A.card ≤ q ∧
    ∀ X Y : Finset U, (∀ i ∈ A, i ∈ X ↔ i ∈ Y) → f X = f Y

def observe (f : Map U) (x : Question U) := f x.val

def Meets (S Y : Finset U) := ∃ i ∈ S, i ∈ Y

def Hits (S : Finset U) (N : Finset (Finset U)) := ∀ Y ∈ N, Meets S Y

/-- The negative replies still have a small hitting set.
No such hitting set can meet a positive reply. -/
structure Possible (q : ℕ) (N P : Finset (Finset U)) : Prop where
  legal : ∀ Y ∈ P, Y.Nonempty
  witness : ∃ S : Finset U, S.card ≤ q ∧ Hits S N
  avoids : ∀ S : Finset U, S.card ≤ q → Hits S N → ∀ Y ∈ P, ¬ Meets S Y

def Agrees (f : Map U) (N P : Finset (Finset U)) :=
  (∀ Y ∈ N, f Y = false) ∧ (∀ Y ∈ P, f Y = true)

theorem answer (ok : Possible q N P) (Y : Question U) :
    Possible q (insert Y.val N) P ∨ Possible q N (insert Y.val P) := by
  by_cases can : ∃ S : Finset U, S.card ≤ q ∧ Hits S (insert Y.val N)
  ·
    left
    refine ⟨ok.legal,can,?_⟩
    intro S size covers
    exact ok.avoids S size (fun Z hz => covers Z (mem_insert_of_mem hz))
  right
  refine ⟨?_,ok.witness,?_⟩
  ·
    intro Z hz
    rcases mem_insert.mp hz with rfl | past
    · exact Y.property
    exact ok.legal _ past
  intro S size covers Z hz
  rcases mem_insert.mp hz with rfl | past
  ·
    intro hit
    apply can
    refine ⟨S,size,?_⟩
    intro X hx
    rcases mem_insert.mp hx with rfl | old
    · exact hit
    exact covers X old
  exact ok.avoids S size covers Z past

theorem tight (ok : Possible q N P) (hp : P.Nonempty)
    (size : S.card ≤ q) (hit : Hits S N) : S.card = q := by
  obtain ⟨Y,hy⟩ := hp
  obtain ⟨x,hx⟩ := ok.legal Y hy
  by_contra ne
  have small := card_insert_le x S
  have more : Hits (insert x S) N := by
    intro Z hz
    obtain ⟨i,hi,mem⟩ := hit Z hz
    exact ⟨i,mem_insert_of_mem hi,mem⟩
  exact ok.avoids _ (by omega) more Y hy ⟨x,mem_insert_self _ _,hx⟩

theorem repeated [Nonempty U] (ok : Possible q N P) (hp : P.Nonempty)
    (size : S.card ≤ q) (hit : Hits S N)
    (targets : ∀ t ∈ T, ∃ Y ∈ P, t ∈ Y) :
    ∃ R : Finset U, R ⊆ S ∧ R.card + q ≤ N.card ∧
      ∀ Y ∈ N, Meets T Y → Meets R Y := by
  have exactSize := tight ok hp size hit
  unfold Hits Meets at hit
  choose! pick chosen belongs using hit
  let fiber := fun i => N.filter fun Y => pick Y = i
  have cost : ∀ i ∈ S, 1 ≤ (fiber i).card := by
    intro i hi
    by_contra! empty
    have smaller := card_erase_add_one hi
    have rest : Hits (S.erase i) N := by
      intro Y hy
      refine ⟨pick Y,mem_erase.mpr ⟨?_,chosen Y hy⟩,belongs Y hy⟩
      intro eq
      exact Nat.not_lt_of_le (card_pos.mpr ⟨Y,mem_filter.mpr ⟨hy,eq⟩⟩) empty
    have forced := tight ok hp (by omega) rest
    omega
  let R := S.filter fun i => 2 ≤ (fiber i).card
  have budget : R.card + q ≤ N.card := by
    have rate : ∀ i ∈ S, (if i ∈ R then 1 else 0) + 1 ≤ (fiber i).card := by
      intro i hi
      by_cases heavy : i ∈ R
      · rw [if_pos heavy]; exact (mem_filter.mp heavy).2
      rw [if_neg heavy,zero_add]; exact cost _ hi
    have total := sum_le_sum rate
    rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,mul_one] at total
    have sub : R ⊆ S := filter_subset _ _
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub,exactSize] at total
    apply total.trans
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  refine ⟨R,filter_subset _ _,budget,?_⟩
  intro Y hy touch
  refine ⟨pick Y,mem_filter.mpr ⟨chosen Y hy,?_⟩,belongs Y hy⟩
  by_contra! unique
  have pos := cost _ (chosen Y hy)
  obtain ⟨X,only⟩ := card_eq_one.mp (show (fiber (pick Y)).card = 1 by omega)
  have same : Y = X := mem_singleton.mp (only ▸ (show Y ∈ fiber (pick Y) from mem_filter.mpr ⟨hy,rfl⟩))
  subst X
  obtain ⟨t,ht,mem⟩ := touch
  obtain ⟨Z,hz,present⟩ := targets t ht
  have old := card_erase_add_one (chosen Y hy)
  have cap := card_insert_le t (S.erase (pick Y))
  have alt : Hits (insert t (S.erase (pick Y))) N := by
    intro A ha
    by_cases eq : A = Y
    · subst A; exact ⟨t,mem_insert_self _ _,mem⟩
    refine ⟨pick A,mem_insert_of_mem (mem_erase.mpr ⟨?_,chosen A ha⟩),belongs A ha⟩
    intro collision
    have same' : A ∈ fiber (pick Y) := mem_filter.mpr ⟨ha,collision⟩
    rw [only] at same'
    exact eq (mem_singleton.mp same')
  exact ok.avoids _ (by omega) alt _ hz ⟨t,mem_insert_self _ _,present⟩

omit [DecidableEq U] in
theorem unchanged (A : Finset U) {X Y : Finset U}
    (same : ∀ i ∈ A, i ∈ X ↔ i ∈ Y) : Meets A X ↔ Meets A Y := by
  constructor
  ·
    rintro ⟨i,hi,hx⟩
    exact ⟨i,hi,(same i hi).mp hx⟩
  rintro ⟨i,hi,hy⟩
  exact ⟨i,hi,(same i hi).mpr hy⟩

omit [DecidableEq U] in
theorem one (ok : Possible q N P) :
    ∃ f : Map U, Junta f q ∧ Agrees f N P ∧ f ∅ = true := by
  obtain ⟨S,size,hit⟩ := ok.witness
  let f : Map U := fun Y => decide (¬ Meets S Y)
  refine ⟨f,⟨S,size,?_⟩,⟨?_,?_⟩,?_⟩
  ·
    intro X Y same
    unfold f
    simp only [unchanged S same]
  ·
    intro Y hy
    exact decide_eq_false (not_not.mpr (hit Y hy))
  ·
    intro Y hy
    exact decide_eq_true (ok.avoids S size hit Y hy)
  simp [f,Meets]

theorem zero [Nonempty U] (ok : Possible q N P) (budget : N.card + P.card ≤ 2*q) :
    ∃ f : Map U, Junta f q ∧ Agrees f N P ∧ f ∅ = false := by
  by_cases hp : P.Nonempty
  ·
    obtain ⟨S,size,hit⟩ := ok.witness
    choose! mark marked using ok.legal
    let T := P.image mark
    have targets : ∀ t ∈ T, ∃ Y ∈ P, t ∈ Y := by
      intro t ht
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp ht
      exact ⟨Y,hy,marked Y hy⟩
    obtain ⟨R,sub,paid,blocks⟩ := repeated ok hp size hit targets
    let f : Map U := fun Y => decide (Meets T Y ∧ ¬ Meets R Y)
    refine ⟨f,⟨T ∪ R,?_,?_⟩,⟨?_,?_⟩,?_⟩
    ·
      have few : T.card ≤ P.card := card_image_le
      exact (card_union_le _ _).trans (by omega)
    ·
      intro X Y same
      unfold f
      have left := unchanged T (X := X) (Y := Y) (fun i h => same i (mem_union_left _ h))
      have right := unchanged R (X := X) (Y := Y) (fun i h => same i (mem_union_right _ h))
      simp only [left,right]
    ·
      intro Y hy
      apply decide_eq_false
      rintro ⟨touch,miss⟩
      exact miss (blocks Y hy touch)
    ·
      intro Y hy
      apply decide_eq_true
      refine ⟨⟨mark Y,mem_image_of_mem _ hy,marked Y hy⟩,?_⟩
      rintro ⟨i,hi,mem⟩
      exact ok.avoids S size hit Y hy ⟨i,sub hi,mem⟩
    simp [f,Meets]
  rw [not_nonempty_iff_eq_empty.mp hp]
  exact ⟨fun _ => false,⟨∅,by simp,fun _ _ _ => rfl⟩,⟨fun _ _ => rfl,by simp⟩,rfl⟩

/-- The final bit is still undetermined after any adaptive play
against the adversary of total length at most twice the budget. -/
theorem play [Nonempty U] (p : Plan (Question U)) (ok : Possible q N P)
    (budget : p.cost + N.card + P.card ≤ 2*q) :
    ∃ f : Map U, Junta f q ∧ Agrees f N P ∧ p.run (observe f) ≠ f ∅ := by
  induction p generalizing N P
  ·
    rename_i b
    rw [Plan.cost] at budget
    cases b
    ·
      obtain ⟨f,s,ag,h⟩ := one ok
      exact ⟨f,s,ag,by simp [Plan.run,h]⟩
    obtain ⟨f,s,ag,h⟩ := zero ok (by omega)
    exact ⟨f,s,ag,by simp [Plan.run,h]⟩
  rename_i Y next ih
  rw [Plan.cost] at budget
  rcases answer ok Y with negative | positive
  ·
    have count := card_insert_le Y.val N
    obtain ⟨f,s,ag,fail⟩ := ih false negative (by omega)
    have no : observe f Y = false := ag.1 _ (mem_insert_self _ _)
    refine ⟨f,s,⟨fun Z hz => ag.1 Z (mem_insert_of_mem hz),ag.2⟩,?_⟩
    rw [Plan.run,no]
    exact fail
  have count := card_insert_le Y.val P
  obtain ⟨f,s,ag,fail⟩ := ih true positive (by omega)
  have yes : observe f Y = true := ag.2 _ (mem_insert_self _ _)
  refine ⟨f,s,⟨ag.1,fun Z hz => ag.2 Z (mem_insert_of_mem hz)⟩,?_⟩
  rw [Plan.run,yes]
  exact fail

theorem lower [Nonempty U] (p : Plan (Question U))
    (valid : ∀ f : Map U, Junta f q → p.run (observe f) = f ∅) :
    2*q+1 ≤ p.cost := by
  by_contra! small
  have beginGame : Possible q (∅ : Finset (Finset U)) ∅ := ⟨by simp,⟨∅,by simp,by simp [Hits]⟩,by simp⟩
  obtain ⟨f,good,_,bad⟩ := play p beginGame (by simp; omega)
  exact bad (valid f good)

end Direct.Erasure
