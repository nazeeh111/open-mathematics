import BendCopy

namespace Morgan.Stack
open Sweep

variable {X : List Event} {P : Pages} {w v : Ranks} {i j a b z : Nat} {L : List Gap}
  {l : Pairing} {d s : Int} {f h : Nat → Nat} {y : Nat → Nat}

section
variable (r : Reflection X P w i l d z f h) (u : Coherent w v h l)
include r u

theorem Reflection.held {p} (m : p ∈ l) :
    Hold (born (X++whole d l)) v (copied P (w i) f h) p.2 := by
  intro _
  refine ⟨appended ((given l d _).mpr ⟨p.1,m⟩),?_⟩
  rw [u _ m]
  exact r.openAt m

theorem Reflection.follow {p q} (m : p ∈ l) (n : q ∈ l)
    (inside : (w p.1).wrap (w q.1)) :
    Door (copied P (w i) f h) (v p.2) (v q.2) 0 := by
  have first := r.walls _ m
  have second := r.walls _ n
  obtain ⟨u1,u2⟩ := r.interior m
  obtain ⟨v1,v2⟩ := r.interior n
  rw [u p m,u q n]
  simp only [Door,reflect,first.same,second.same]
  exact .endAt (r.shape.rev v2 u2 inside.2) (r.shape.rev u1 v1 inside.1) rfl
    (r.shape.together v2 u2)

theorem Reflection.advance {p} {K : Pairing} (q : (p::K) ⊆ l)
    (nz : ∀ t ∈ p::K, t.1 ≠ 0)
    (m : View (born X) w P (rayPorts p.1 0 (K.map Prod.fst))) :
    View (born (X++whole d l)) v (copied P (w i) f h) (rayPorts p.2 0 (K.map Prod.snd)) := by
  induction K generalizing p with
  | nil =>
    intro g mg
    have e := List.mem_singleton.mp mg
    subst g
    exact valid (r.held u (q List.mem_cons_self)) (by simp [Hold]) (by simp [Walkway])
  | cons b k ih =>
    have pre : b::k ⊆ p::b::k := fun _ t => List.mem_cons_of_mem _ t
    obtain ⟨a,c⟩ := view_cons.mp m
    have pn := nz _ List.mem_cons_self
    have bn := nz b (pre List.mem_cons_self)
    have up := q List.mem_cons_self
    have dn := q (pre List.mem_cons_self)
    have inside := (a.link pn bn).wrap
    exact view_cons.mpr ⟨valid (r.held u up) (r.held u dn)
      (fun _ _ => r.follow u up dn inside),ih (fun _ e => q (pre e)) (fun _ e => nz _ (pre e)) c⟩

end

def Site (P : Pages) (w : Ranks) (a i z : Nat) (s d : Int) :=
  (if right d (w i).page then (w i).hi ≤ z else z ≤ (w i).lo) ∧
  Room P (w i).page (w i).lo z ∧
  (a ≠ 0 → (w a).lo < z ∧ z < (w a).hi) ∧
  (a ≠ 0 → ∀ f c Q, Land (w i) d z f c Q → Door (union (lift f P) Q) ((w a).map f) c (s+d))

theorem locate (ni : i ≠ 0) (ok : (w i).ok) (sign : UnitStep d)
    (g : Valid (born X) w P (gap a i s)) : ∃ z, Site P w a i z s d := by
  have c : (w i).clear P := (g.below ni).2
  by_cases e : a = 0
  · subst a
    refine ⟨flank (right d (w i).page) (w i),?_,?_,by simp,by simp⟩
    · unfold flank; split <;> omega
    · unfold flank; split
      exact c
      exact Room.left c
  obtain ⟨z,side,k,u,v,goal⟩ := choose_site ok c (g.link e ni) sign
  exact ⟨z,side,k,fun _ => ⟨u,v⟩,fun _ => goal⟩

theorem land_bounds (v : Site P w a i z s d)
    (ni : i ≠ 0) (g : Valid (born X) w P (gap a i s)) {c Q}
    (k : Land (w i) d z f c Q) (na : a ≠ 0) :
    f (w a).lo < zoneL f (w i) c ∧ zoneR f (w i) c < f (w a).hi := by
  obtain ⟨left,right⟩ := (g.link na ni).wrap
  obtain ⟨p,q⟩ := v.2.2.1 na
  have := k.inc left
  have := k.inc right
  have := k.lo.low _ p
  have := k.hi.high _ q
  unfold zoneL zoneR
  omega

theorem bend (sign : UnitStep d)
    (fresh : ∀ k, born (whole d ((i,j)::l)) k → ¬born X k)
    (good : (Move.bend d a s i j l).sound)
    (inc : Rising y (L++(Move.bend d a s i j l).ports true))
    (down : Down y (.bend d a s i j l)) (part : Part a 0 L [])
    (st : Sound X (L++(Move.bend d a s i j l).ports true)) :
    Sound (X++(Move.bend d a s i j l).events) (L++(Move.bend d a s i j l).ports false) := by
  obtain ⟨w,P,dn,vis⟩ := st
  obtain ⟨pre,mid⟩ := view_append.mp vis
  obtain ⟨gap0,tail⟩ := view_cons.mp mid
  let K := (i,j)::l
  have live (p) (m : p ∈ K) : p.1 ≠ 0 ∧ p.2 ≠ 0 :=
    good (.change d p.1 p.2) (List.mem_map.mpr ⟨p,m,rfl⟩ : _ ∈ whole d K)
  have old (x) (m : x ∈ K.map Prod.fst) : x ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact (live _ hp).1
  have new (x) (m : x ∈ K.map Prod.snd) : x ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact (live _ hp).2
  have ni : i ≠ 0 := (live _ List.mem_cons_self).1
  have strong : Strong y K :=
    ⟨ordered_list _ (a := a) (s := s) old (fun _ k => inc _ (List.mem_append.mpr (.inr k))),
     ordered_list _ (a := a) (s := s+d) new down⟩
  have bi : born X i := (gap0.below ni).1
  have ok := dn.clean.ok bi
  obtain ⟨z,site⟩ := locate ni ok sign gap0
  obtain ⟨f,h,m⟩ := mirror_exists (w i) d z
  have ref : Reflection X P w i K d z f h := by
    refine ⟨dn,bi,?_,m,site.1,site.2.1⟩
    intro p mem
    exact aligned (l.map Prod.fst) ni (fun _ t => old _ (List.mem_cons_of_mem _ t))
      tail (List.mem_map.mpr ⟨p,mem,rfl⟩ : _ ∈ K.map Prod.fst)
  obtain ⟨v,keep,update,done⟩ := ref.assign strong fresh
  let T := sheet P (w i) f h
  let G := reflect h (w i)
  have sk : Land (w i) d z f G T := m.land ok
  have bd := land_bounds site ni gap0 sk
  have outer : View (born X) (fun x => (w x).map f) (copied P (w i) f h) L :=
    Part_above (Q := T) part (pre.map m.inc) sk.area bd
  have start : Valid (born (X++whole d K)) v (copied P (w i) f h) (gap a j (s+d)) := by
    refine valid ?_ (ref.held update (p := (i,j)) List.mem_cons_self) ?_
    · intro na
      have ba : born X a := (gap0.above na).1
      refine ⟨(keep _ ba).1,?_⟩
      rw [(keep _ ba).2]
      exact clear_add (Room.map (gap0.above na).2 m.inc) sk.area (bd na).1 (bd na).2
    intro na _
    have ba : born X a := (gap0.above na).1
    rw [(keep _ ba).2,update (i,j) List.mem_cons_self]
    exact site.2.2.2 na _ _ _ sk
  exact ⟨v,_,done,view_append.mpr ⟨View.keep outer keep,view_cons.mpr ⟨start,
    ref.advance update (p := (i,j)) (K := l) (fun _ t => t) (fun _ n => (live _ n).1) tail⟩⟩⟩

end Morgan.Stack
