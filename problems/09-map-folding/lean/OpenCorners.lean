import InsertionZone
import EmptyBay

namespace Morgan.Stack
open Sweep

variable {X : List Event} {L R : List Gap} {P : Pages} {w : Ranks}
  {a b i j : Nat} {s : Int}

theorem opening (ni : ¬born X i) (nj : ¬born X j)
    (st : Sound X (L++([gap a b s]++R))) :
    Sound (X++[.turn true i j]) (L++(expanded a i j b s++R)) := by
  obtain ⟨w,P,z,d,v,q⟩ := findBay st
    (show gap a b s ∈ L++([gap a b s]++R) from List.mem_append.mpr (.inr List.mem_cons_self))
  obtain ⟨f,sp⟩ := space 3
  obtain ⟨c,k,fc,fk,same,diff⟩ := flank_pair sp z i j
  have tight : c.lo ≤ k.lo ∧ k.hi ≤ c.hi := by
    by_cases e : i = j
    · rw [same e]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    exact ⟨Nat.le_of_lt (diff e).1,Nat.le_of_lt (diff e).2⟩
  have h : BayPair f z c k := ⟨fc,fk,q.regular,tight.1,tight.2,sp.strict⟩
  let Y : List Event := [.turn true i j]
  let old t := (w t).map f
  let u t := if t = i then c else if t = j then k else old t
  let F := union (lift f P) (ties z c k)
  have ci : u i = c := if_pos rfl
  have kj : u j = k := by
    by_cases e : i = j
    · rw [← e,ci,same e]
    simp [u,Ne.symm e]
  have kept : Keeps (born X) old (born (X++Y)) u := by
    intro r m
    have g : r ≠ i := fun p => ni (p ▸ m)
    have g' : r ≠ j := fun p => nj (p ▸ m)
    exact ⟨retained m,by simp [u,g,g']⟩
  have prod (x) : born Y x ↔ x = i ∨ x = j := by simp [Y,born,gave]
  have bi : born (X++Y) i := appended ((prod _).mpr (.inl rfl))
  have bj : born (X++Y) j := appended ((prod _).mpr (.inr rfl))
  have done : Done (X++Y) u F := by
    apply (d.map sp.strict).extend (Q := ties z c k) kept
    · rw [show born (X++Y) = (fun a => born X a ∨ born Y a) by
        funext x; exact propext born_append]
      refine Clean.more (Y := Y) (Q := ties z c k) (d.clean.map sp.strict) (fun i t => (kept i t).2) ?_ ?_ ?_
        (h.install d.clean.plane)
      · intro r m
        rcases (prod _).mp m with rfl|rfl
        · rw [ci]; exact fc.ok q.regular h.inc
        · rw [kj]; exact fk.ok q.regular h.inc
      · intro r t m n
        rcases (prod _).mp n with rfl|rfl
        · rw [ci]; exact fc.separate (q.clear r m)
        · rw [kj]; exact fk.separate (q.clear r m)
      · intro x y m n ne
        rcases (prod _).mp m with g|g <;> rcases (prod _).mp n with k'|k'
        · omega
        · rw [g,k',ci,kj]; exact .inr (.inr (.inl (diff (by omega))))
        · rw [g,k',ci,kj]; exact .inr (.inr (.inr (diff (by omega))))
        omega
    · intro e t
      have := List.mem_singleton.mp t
      subst e
      intro ne
      rw [ci,kj]
      refine ⟨diff ne,fc.page.trans fk.page.symm,.inr ⟨?_,.inl ⟨rfl,rfl⟩⟩,
        .inr ⟨?_,.inr ⟨rfl,rfl⟩⟩⟩ <;> simp [fc.page]
    · intro e t x m
      have := List.mem_singleton.mp t
      subst e
      rcases m with k|k
      · exact k.symm ▸ bi
      exact k.symm ▸ bj
  have oldView := View.keep (h.keepView v) kept
  obtain ⟨left,body⟩ := view_append.mp oldView
  obtain ⟨g,right⟩ := view_cons.mp body
  have fulli : (u i).clear F := by
    rw [ci]; unfold Wall.clear; rw [fc.page]
    exact untouched (fc.old q.light)
  have fullj : (u j).clear F := by
    rw [kj]; unfold Wall.clear; rw [fk.page]
    exact untouched (fk.old q.light)
  have start : Valid (born (X++Y)) u F (gap a i s) := by
    refine valid g.above (held bi fulli) ?_
    intro ha _
    have ba : born X a := ((v _ (List.mem_append.mpr (.inr List.mem_cons_self))).above ha).1
    rw [(kept a ba).2,ci]
    exact h.openDoor (q.entry ha)
  have stop : Valid (born (X++Y)) u F (gap j b 0) := by
    refine valid (held bj fullj) g.below ?_
    intro _ hb
    have bb : born X b := ((v _ (List.mem_append.mpr (.inr List.mem_cons_self))).below hb).1
    rw [(kept b bb).2,kj]
    unfold old
    rw [q.below hb]
    refine Walk.endAt fk.around.1 fk.around.2 fk.page.symm ?_
    exact untouched (Room.near (Room.left q.light) (Strict.near h.inc _) fk.low)
  refine ⟨u,F,done,view_append.mpr ⟨left,?_⟩⟩
  by_cases e : i = j
  · subst j
    rw [expanded,if_pos rfl]
    exact view_cons.mpr ⟨start,view_cons.mpr ⟨stop,right⟩⟩
  have m : Valid (born (X++Y)) u F (gap i j 0) := by
    refine valid (held bi fulli) (held bj fullj) ?_
    intro _ _
    rw [ci,kj]
    refine Walk.endAt (diff e).1 (diff e).2 (fk.page.trans fc.page.symm) ?_
    rw [fk.page]
    exact untouched (Room.near (Room.left q.light) fk.low fc.low)
  rw [expanded,if_neg e]
  exact view_cons.mpr ⟨start,view_cons.mpr ⟨m,view_cons.mpr ⟨stop,right⟩⟩⟩

end Morgan.Stack
