import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel

/-! Refutations of tilings by translations of a finite set and its negative.
A cell remembers the orientation of its tile and its own index in the tile.
The index must be the prescribed one at every site of that copy. -/
namespace GolayTile
abbrev P := ℤ × ℤ
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- False is the given orientation and true is the negative. -/
def step (b : Bool) (u v : P) : P := if b then u-v else v-u

variable {G : Type*} [AddCommGroup G]

structure Cover (S : List P) (φ : P →+ G) where
  atSite : G → P
  neg : G → Bool
  allowed : ∀ x, atSite x ∈ S
  placed : ∀ x v, v ∈ S →
    let y := x + φ (step (neg x) (atSite x) v)
    atSite y = v ∧ neg y = neg x

/-- Sets closed under completing each tile through an occupied site. -/
def closed (S : List P) (pos : P → P) (rev : P → Bool) (D : List P) :=
  ∀ p ∈ D, ∀ q ∈ S, p + step (rev p) (pos p) q ∈ D

/-- Positions of a putative tile covering h at its site u. -/
def stamps (S : List P) (h u : P) (r : Bool) :=
  S.map (fun v => h + step r u v)

def meets (D E : List P) : Bool := E.any (fun x => decide (x ∈ D))

/-- Test the next hole. Every tile covering it must either collide with
the occupied list or lead to another checked obstruction. -/
def fail (S D : List P) : List P → Bool
  | [] => false
  | h :: hs => decide (h ∉ D) &&
    S.all (fun u => [false,true].all (fun r =>
      meets D (stamps S h u r) || fail S (stamps S h u r ++ D) hs))

private lemma return_step (p u v : P) (r : Bool) :
    p + step r u v + step r v u = p := by
  cases r <;> simp [step] <;> abel

private lemma next_step (p u v w : P) (r : Bool) :
    p + step r u v + step r v w = p + step r u w := by
  cases r <;> simp [step] <;> abel

theorem reject {S D : List P} {pos : P → P} {rev : P → Bool}
    (allowed : ∀ x, pos x ∈ S)
    (placed : ∀ x v, v ∈ S →
      pos (x + step (rev x) (pos x) v) = v ∧
      rev (x + step (rev x) (pos x) v) = rev x)
    {holes : List P} (sat : closed S pos rev D)
    (cert : fail S D holes=true) : False := by
  induction holes generalizing D with
  | nil => simp [fail] at cert
  | cons h hs ih =>
    rw [fail,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
    have t:=cert.2 (pos h) (allowed h)
    rw [List.all_eq_true] at t
    have z:=t (rev h) (by cases rev h <;> simp)
    rw [Bool.or_eq_true] at z
    rcases z with bad|ok
    · rw [meets,List.any_eq_true] at bad
      obtain ⟨x,hx,hit⟩:=bad
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
      have b := sat _ (of_decide_eq_true hit) _ (allowed h)
      rw [(placed h v hv).1,(placed h v hv).2,return_step] at b
      exact cert.1 b
    · refine ih ?_ ok
      intro p hp w hw
      rcases List.mem_append.mp hp with a|b
      · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp a
        rw [(placed h v hv).1,(placed h v hv).2,next_step]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨w,hw,rfl⟩))
      exact List.mem_append.mpr (Or.inr (sat p b w hw))

/-- A refutation on the abstract two-dimensional grid works after any
additive map to an abelian group, including a cyclic quotient. -/
theorem no_cover {S holes : List P} (cert : fail S S holes=true)
    (φ : P →+ G) : IsEmpty (Cover S φ) := by
  constructor
  intro c
  let k := c.neg 0
  let f (p : P) := φ (step k (c.atSite 0) p)
  let pos (p : P) := c.atSite (f p)
  let r (p : P) := c.neg (f p) ^^ k
  have eq (x v : P) :
      f (x + step (r x) (pos x) v)=
      f x + φ (step (c.neg (f x)) (pos x) v) := by
    unfold r
    change φ _=φ _ + φ _
    rw [←map_add]
    apply congrArg φ
    generalize c.neg (f x) = b
    cases b <;> cases k <;> simp [step] <;> abel
  have placed (x v : P) (hv : v∈S) :
      pos (x + step (r x) (pos x) v)=v ∧
      r (x + step (r x) (pos x) v)= r x := by
    have t:=c.placed (f x) v hv
    change c.atSite (f (x + step (r x) (pos x) v))=v ∧
      (c.neg (f (x + step (r x) (pos x) v)) ^^ k)=r x
    rw [eq]
    exact ⟨t.1,congrArg (fun z => z ^^ k) t.2⟩
  have sat : closed S pos r S := by
    intro p hp v hv
    have t:=c.placed 0 p hp
    simp only [zero_add] at t
    have h1 : pos p=p := t.1
    have h2 : r p=false := by
      change (c.neg (φ (step (c.neg 0) (c.atSite 0) p)) ^^ c.neg 0) = false
      rw [t.2]; cases c.neg 0 <;> rfl
    rw [h1,h2]
    simpa [step] using hv
  exact reject (fun x => c.allowed (f x)) placed sat cert

#print axioms no_cover
end GolayTile
