import Bins

/-! The two kinds of placement in the counting lemma. A guarded placement
    may have variable width. Only the two individual endpoint ranges are
    short. For sliding starts there is no extra root test at all. -/
namespace Nets
open Plan

inductive Room where
  | locked (u v d : Int)
  | sliding (u : Int) (len : Nat)

def Room.admits (env : Room) (w : Word) (t : Placement) : Prop :=
  match env with
  | .locked a b d => Guard w a b d t.seg
  | .sliding u n => u ≤ t.s ∧ t.s ≤ u+n ∧ t.p.width=n

def Allowed (m : Nat) (env : Room) (w : Word) (t : Placement) : Prop :=
  t.p.size = m ∧ Fits w t.s t.p ∧ env.admits w t

def Room.shorter (env : Room) (e : Limb) : Room :=
  match env with
  | .locked a b d => .locked a (b-e.gap) d
  | .sliding _ n => .sliding (e.x-↑(n-e.gap)) (n-e.gap)

def insertAt (e : Limb) (t : Placement) : Placement :=
  ⟨t.s,putBack e.x e.len e.inside t.s t.p⟩

variable {m n j B C R : Nat} {env : Room} {w : Word} {e : Limb} {t : Placement}
variable {P : Placement → Prop} {a : Int}

theorem Allowed.erase (h : Allowed (m+1) env w t) (f : Selected (m+1) t e)
    (size : e.inside.size=j) :
    ∃ v, Allowed (m-j) (env.shorter e) (splice w e.x e.gap) v ∧ insertAt e v = t := by
  obtain ⟨q,r,p⟩ := f.pick
  obtain ⟨ll,rr,wd,sz,_⟩ := p.sizes
  obtain ⟨tm,fit,cond⟩ := h
  refine ⟨⟨t.s,r⟩,⟨by dsimp; omega,p.contract fit,?_⟩,?_⟩
  · cases env with
    | locked u v d => exact p.guard cond
    | sliding u n =>
      simp only [Room.admits] at cond
      simp only [Room.shorter,Room.admits,Limb.gap]
      omega
  · change Placement.mk t.s (putBack e.x e.len e.inside t.s r) = _
    rw [p.inverse fit]

def Estimate (m B : Nat) := ∀ env w, Few B (Allowed m env w)

theorem forLimb (ih : Estimate (m-j) B) (hp : ∀ t, P t → Allowed (m+1) env w t)
    (e : Limb) : Few B (fun t => P t ∧ Selected (m+1) t e ∧ e.inside.size=j) := by
  apply (ih (env.shorter e) (splice w e.x e.gap)).image (insertAt e)
  exact fun t h => (hp t h.1).erase h.2.1 h.2.2

theorem fewByInjection {α β : Type} {U : α → Prop} {V : β → Prop}
    (hi : Few n V) (f : α → β) (hf : ∀ t, U t → V (f t))
    (inj : ∀ s t, U s → U t → f s = f t → s=t) : Few n U := by
  have out : Few (n*1) U := by
    apply Few.byCover hi (fun t i => f t=i)
    · exact fun x ux => ⟨f x,hf x ux,rfl⟩
    · intro i _
      apply Few.unique
      exact fun s t hs ht => inj s t hs.1 ht.1 (hs.2.trans ht.2.symm)
  simpa using out

def Possible (m j : Nat) (P : Placement → Prop) (e : Limb) :=
  ∃ t, P t ∧ Selected m t e ∧ e.inside.size=j

theorem byBins {Q : Limb → Prop} {i k : Nat} (ih : Estimate j B)
    (hp : ∀ t, P t → Allowed (m+1) env w t)
    (sc : Scale (m+1) R a P) (positive : 0<R)
    (hiq : ∀ e, Q e → Possible (m+1) j P e ∧
       bin (m+1) R a i e.child.s ∧ bin (m+1) R a k e.child.seg.b) : Few B Q := by
  have holds : ∀ e, Q e → Leg w e.x e.len e.inside := by
    intro e h
    obtain ⟨t,ht,x,_⟩ := (hiq e h).1
    obtain ⟨q,r,y⟩ := x.pick
    exact (y.parts (hp t ht).2.1).1
  apply fewByInjection
    (ih (.locked (loc (m+1) R a i) (loc (m+1) R a k) (↑(mesh (m+1) R)-1)) w) Limb.child
  · intro e h
    obtain ⟨⟨t,ht,x,s⟩,l,r⟩ := hiq e h
    obtain ⟨q,u,y⟩ := x.pick
    have f := hp t ht
    exact ⟨s,(y.parts f.2.1).2,x.smallWindow positive (sc.floor t ht) l r f.2.1⟩
  · exact fun e f he hf => firstFailure (holds e he) (holds f hf)

theorem fewLimbs (ih : Estimate j B)
    (hp : ∀ t, P t → Allowed (m+1) env w t)
    (sc : Scale (m+1) R a P) (pos : 0<R) :
    Few (slots (m+1)*(slots (m+1)*B)) (Possible (m+1) j P) := by
  apply Few.byCover (Few.range _) (fun e i => bin (m+1) R a i e.child.s)
  · rintro _ ⟨t,ht,x,_⟩; exact (x.bins (by omega) sc ht).1
  · intro i _
    apply Few.byCover (Few.range _) (fun e k => bin (m+1) R a k e.child.seg.b)
    · rintro _ ⟨⟨t,ht,x,_⟩,_⟩; exact (x.bins (by omega) sc ht).2
    · intro k _
      exact byBins (i:=i) (k:=k) ih hp sc pos (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)

end Nets
