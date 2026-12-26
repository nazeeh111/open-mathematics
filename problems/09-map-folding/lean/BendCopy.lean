import ReversedStrip
import MovingChain

namespace Morgan.Stack
open Sweep

variable {X : List Event} {P : Pages} {w v : Ranks} {i j a b z : Nat}
  {l : Pairing} {d : Int} {f h : Nat → Nat} {y : Nat → Nat}

structure Reflection (X : List Event) (P : Pages) (w : Ranks) (i : Nat) (l : Pairing)
    (d : Int) (z : Nat) (f h : Nat → Nat) : Prop where
  old : Done X w P
  main : born X i
  walls : ∀ a ∈ l, Aligned (born X) w P i a.1
  shape : Mirror (w i) d z f h
  site : if right d (w i).page then (w i).hi ≤ z else z ≤ (w i).lo
  access : Room P (w i).page (w i).lo z

def copied (P : Pages) (b : Wall) (f h : Nat → Nat) :=
  union (lift f P) (sheet P b f h)

variable (r : Reflection X P w i l d z f h)
include r

theorem Reflection.interior {p} (k : p ∈ l) :
    InBand (w i) (w p.1).lo ∧ InBand (w i) (w p.1).hi := by
  have u := r.walls _ k
  have ok := r.old.clean.ok u.live
  have := u.low
  have := u.high
  unfold Wall.ok at ok
  unfold InBand
  omega

theorem Reflection.good {p} (k : p ∈ l) :
    (reflect h (w p.1)).ok := by
  obtain ⟨u,v⟩ := r.interior k
  exact r.shape.rev u v (r.old.clean.ok (r.walls _ k).live)

theorem Reflection.openAt {p} (k : p ∈ l) :
    (reflect h (w p.1)).clear (copied P (w i) f h) := by
  obtain ⟨u,v⟩ := r.interior k
  simp only [Wall.clear,reflect,(r.walls _ k).same]
  exact r.shape.together v u

theorem Reflection.moved {p} (k : p ∈ l) :
    Flip (copied P (w i) f h) ((w p.1).map f) (reflect h (w p.1)) d := by
  obtain ⟨u,v⟩ := r.interior k
  have t := r.walls _ k
  have cl : Room P (w i).page (w p.1).lo (w p.1).hi := by
    rw [← t.same]; exact t.view
  refine ⟨rfl,?_,.inr ⟨t.same,_,u,t.link,rfl,rfl⟩,
    .inr ⟨t.same,_,v,Room.trans (Room.symm cl) t.link,rfl,rfl⟩⟩
  simp only [Wall.map,reflect,t.same,Wall.before]
  have hv := r.shape.atSide r.site v v
  have hu := r.shape.atSide r.site u u
  cases e : right d (w i).page <;> simp [e] at * <;> assumption

def Coherent (w v : Ranks) (h : Nat → Nat) (l : Pairing) :=
  ∀ p ∈ l, v p.2 = reflect h (w p.1)

theorem Reflection.assign (strong : Strong y l)
    (fresh : ∀ k, born (whole d l) k → ¬born X k) :
    ∃ v, Keeps (born X) (fun i => (w i).map f) (born (X++whole d l)) v ∧
      Coherent w v h l ∧ Done (X++whole d l) v (copied P (w i) f h) := by
  classical
  obtain ⟨prev,orig⟩ := origins strong
  let O k := (w k).map f
  let Y := whole d l
  let g k := if born Y k then reflect h (w (prev k)) else O k
  have fg {p} (m : p ∈ l) : born Y p.2 := (given l d _).mpr ⟨p.1,m⟩
  have changed : Coherent w g h l := by
    intro p m
    unfold g
    rw [if_pos (fg m),orig p.1 p.2 m]
  have keep : Keeps (born X) O (born (X++Y)) g := by
    intro k old
    exact ⟨retained old,if_neg (fun b => fresh k b old)⟩
  refine ⟨g,keep,changed,?_⟩
  apply (r.old.map r.shape.inc).extend (Q := sheet P (w i) f h) keep
  · rw [show born (X++whole d l) = (fun i => born X i ∨ born Y i) by
      funext x; exact propext born_append]
    refine Clean.more (Y := Y) (Q := sheet P (w i) f h)
      (r.old.clean.map r.shape.inc) (fun k b => (keep k b).2) ?_ ?_ ?_
      (r.shape.draw r.site r.access r.old.clean.plane)
    · intro k hk
      obtain ⟨x,m⟩ := (given l d _).mp hk
      rw [changed (x,k) m]; exact r.good m
    · intro k n old gn
      obtain ⟨x,m⟩ := (given l d _).mp gn
      obtain ⟨lo,hi⟩ := r.interior m
      rw [changed (x,n) m]
      exact r.shape.separate (r.old.clean.ok old) lo hi (r.old.clean.ok (r.walls _ m).live)
    · intro k n pk pn ne
      obtain ⟨x,m⟩ := (given l d _).mp pk
      obtain ⟨z,nz⟩ := (given l d _).mp pn
      obtain ⟨lo,hi⟩ := r.interior m
      obtain ⟨lo',hi'⟩ := r.interior nz
      have diff := r.old.clean.distinct (r.walls _ m).live (r.walls _ nz).live
        (fun e => ne ((strong.iff m nz).mp e))
      rw [changed (x,k) m,changed (z,n) nz]
      exact r.shape.distinct lo hi lo' hi' diff
  · intro e m
    obtain ⟨⟨u,v⟩,n,rfl⟩ := List.mem_map.mp m
    change Flip _ (g u) (g v) d
    rw [(keep u (r.walls _ n).live).2,changed (u,v) n]
    exact r.moved n
  · intro e m k t
    obtain ⟨⟨u,v⟩,n,rfl⟩ := List.mem_map.mp m
    change k = u ∨ k = v at t
    rcases t with rfl|rfl
    · exact retained (r.walls _ n).live
    exact appended (fg n)

end Morgan.Stack
