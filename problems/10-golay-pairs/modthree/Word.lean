import Residue
namespace RationalGolay
namespace Three
set_option maxHeartbeats 550000
set_option Elab.async false
local instance wordPrime : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev FCol := ℕ → F × F

def act (t : F) (v : FCol) : FCol := fun i =>
  ((v i).1 - t*(v i).2,
   match i with
   | 0 => 0
   | j+1 => t*(v j).1+(v j).2)

def word : List F → FCol
  | [] => fun i => if i=0 then (1,0) else (0,0)
  | t::l => act t (word l)

def active : List F → ℕ
  | [] => 0
  | t::l => (if t=0 then 0 else 1)+active l

def models (v : Col) (w : FCol) : Prop :=
  ∀ i, Res (v i).1 (w i).1 ∧ Res (v i).2 (w i).2

def removeFirst (w : FCol) : FCol := fun i =>
  let t := (w 1).2
  (((w i).1+t*(w (i+1)).2)/(1+t^2), ((w (i+1)).2-t*(w i).1)/(1+t^2))

lemma tail {v : Col} {w : FCol} (h : models v w) :
    models (peel v) (removeFirst w) := by
  intro i
  have a:=(h i).1
  have b:=(h (i+1)).2
  have t:=(h 1).2
  exact ⟨(a.add (t.mul b)).div t.norm (den _), (b.sub (t.mul a)).div t.norm (den _)⟩

theorem reduces {L : List ℚ} {w : FCol} (h : models (run L) w) :
    ∃ l : List F, List.Forall₂ Res L l := by
  induction L generalizing w with
  | nil => exact ⟨[],.nil⟩
  | cons t L ih =>
    have e:=(h 1).2
    rw [(peel_run t L).1] at e
    have g:=tail h
    rw [(peel_run t L).2] at g
    obtain ⟨l,hl⟩:=ih g
    exact ⟨_::l,.cons e hl⟩

theorem evaluate {L : List ℚ} {l : List F} (h : List.Forall₂ Res L l) :
    models (run L) (word l) ∧ Res (cost L) ((-1:F)^active l) := by
  induction h with
  | nil =>
    refine ⟨?_,by simpa only [cost,active,pow_zero] using r1⟩
    intro i
    by_cases e:i=0
    · simp only [run,one,word,if_pos e]
      exact ⟨r1,r0⟩
    · simp only [run,one,word,if_neg e]
      exact ⟨r0,r0⟩
  | @cons t a L l ht _ ih =>
    refine ⟨?_,?_⟩
    · intro i
      refine ⟨(ih.1 i).1.sub (ht.mul (ih.1 i).2),?_⟩
      cases i with
      | zero => exact r0
      | succ i => exact (ht.mul (ih.1 i).1).add (ih.1 i).2
    · simp only [cost,active,pow_add,← weight]
      exact ht.norm.mul ih.2

theorem unique {L : List ℚ} {l m : List F} (h : List.Forall₂ Res L l)
    (g : List.Forall₂ Res L m) : l=m := by
  induction h generalizing m with
  | nil => cases g; rfl
  | cons e _ ih =>
    cases g with
    | cons a b => exact congrArg₂ List.cons (e.unique a) (ih b)

#print axioms reduces
#print axioms evaluate
end Three
end RationalGolay
