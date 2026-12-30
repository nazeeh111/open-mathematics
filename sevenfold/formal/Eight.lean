import Quadrants
/-! Count the eight corners of a positive cuboid via the last boundary
    occurrences of their images. -/
namespace Nets.Grid
open Rim
variable {S : Paper} {A : Patch S} {d : Box} {π : S.V → Pt} {s : Int} {g : Glue}

def corners (b : Box) : List Pt :=
  [⟨0,0,0⟩,⟨b.a,0,0⟩,⟨0,b.b,0⟩,⟨b.a,b.b,0⟩,
   ⟨0,0,b.c⟩,⟨b.a,0,b.c⟩,⟨0,b.b,b.c⟩,⟨b.a,b.b,b.c⟩]

theorem corner_mem (p : Pt) (d : Box) : p ∈ corners d ↔ corner d p := by
  cases p
  simp [corners,corner,axis]
  omega

theorem eight (h : Sorted d) : (corners d).Nodup := by
  obtain ⟨a,b,c⟩ := h
  have u : d.a≠0 := by omega
  have v : d.b≠0 := by omega
  have w : d.c≠0 := by omega
  simp [corners,u,v,w,Ne.symm u,Ne.symm v,Ne.symm w]

def mark (S : Paper) (π : S.V → Pt) (s : Int) (g : Glue) (p : Pt) (i : Nat) :=
  if g.last i=i ∧ π (S.slot s i)=p then (1:Int) else 0

def marked (S : Paper) (π : S.V → Pt) (s : Int) (g : Glue) : List Pt → Nat → Int
  | [],_ => 0
  | p::r,i => mark S π s g p i + marked S π s g r i

theorem markedFormula (S : Paper) (π : S.V → Pt) (s : Int) (g : Glue)
    (i : Nat) (l : List Pt) (nd : l.Nodup) :
    marked S π s g l i = if g.last i=i ∧ π (S.slot s i)∈l then 1 else 0 := by
  induction l with
  | nil => simp [marked]
  | cons p r ih =>
    obtain ⟨e,u⟩ := List.nodup_cons.mp nd
    rw [marked,ih u]
    by_cases a : π (S.slot s i)=p
    · simp [mark,a,e]
    · simp [mark,a]

theorem Cover.oneCorner (v : Cover A d π) (a : Labels S π s g.last)
    (p : Pt) (c : corner d p) : tally S.P (mark S π s g p)=1 := by
  obtain ⟨x,rfl⟩ := v.solid.exposed _ c
  obtain ⟨i,l,rfl⟩ := v.singular s _ c
  refine Eq.trans ?_ ((tally.unique (g.last i) 1).trans (if_pos (a.bound i l)))
  apply tally.ext
  intro j h
  have e : g.last j=j ∧ π (S.slot s j)=π (S.slot s i) ↔ g.last i=j := by
    constructor
    · rintro ⟨f,q⟩; exact (a.classEq i j l h q.symm).trans f
    · intro u
      rw [← u]
      exact ⟨(a.classEq _ _ l (a.bound _ l) (a.same i l)).symm,(a.same i l).symm⟩
  simp only [mark,e]

theorem Cover.markedSum (v : Cover A d π) (a : Labels S π s g.last)
    (l : List Pt) (all : ∀ p ∈ l, corner d p) :
    tally S.P (marked S π s g l)=l.length := by
  induction l with
  | nil => exact tally.zero S.P
  | cons p r ih =>
    have c := all p (by simp)
    have h := ih (fun x hx => all x (by simp [hx]))
    have f : marked S π s g (p::r) =
        (fun i => mark S π s g p i + marked S π s g r i) := by
      funext i; rw [marked]
    rw [f,tally.add,v.oneCorner a p c,h,List.length_cons]
    omega

theorem Cover.deficit (v : Cover A d π) (a : Labels S π s g.last) :
    tally S.P (fun i => 4*tip g i - prefixSum S.w s g i S.P)=8 := by
  have k := v.markedSum a (corners d) (fun p h => (corner_mem p d).mp h)
  have sum : tally S.P (marked S π s g (corners d))=8 := k
  refine Eq.trans (tally.ext ?_) sum
  intro i li
  rw [markedFormula _ _ _ _ _ _ (eight v.solid.sorted)]
  by_cases e : g.last i=i
  · have c := v.massAt a i li
    rw [e] at c
    rw [c]
    simp only [tip,e,if_true,true_and,corner_mem]
    split <;> decide
  · have z : prefixSum S.w s g i S.P=0 := by
      refine Eq.trans (tally.ext ?_) (tally.zero S.P)
      intro j hj
      have ne : g.last j≠i := by
        intro p
        have x := a.classEq j _ hj (a.bound _ hj) (a.same j hj)
        rw [p] at x
        exact e x.symm
      simp [ne]
    simp [tip,e,z]

theorem Cover.trace (v : Cover A d π) (s : Int) : ∃ g, Trace S d π s g := by
  obtain ⟨m,b⟩ := v.arcs s
  obtain ⟨l,c⟩ := labels S π s
  let q : Glue := ⟨m,l⟩
  refine ⟨q, b.small,b.invol,b.diff,c.bound,c.latest,c.same,c.classEq,b.across,
    fun i _ => A.turn (s+i),v.massAt (g:=q) c,v.deficit (g:=q) c,v.singular s,?_⟩
  intro x y h
  by_cases e : x=y
  · exact Or.inl e
  · exact Or.inr ⟨v.otherOnRim s x y h e,v.otherOnRim s y x h.symm (Ne.symm e)⟩

def Tileable (S : Paper) (A : Patch S) (d : Box) := ∃ π, Cover A d π

theorem cover_bound (S : Paper) (A : Patch S) : Few cap13 (Tileable S A) := by
  apply (grid_bound S).mono (Nat.le_refl _)
  rintro d ⟨π,v⟩
  exact ⟨π,v.solid,fun s _ _ => v.trace s⟩

theorem all_boxes (S : Paper) (A : Patch S) (l : List Box) (nd : l.Nodup)
    (targets : ∀ d ∈ l, Tileable S A d) : l.length < 10^100 := by
  obtain ⟨a,h,c⟩ := cover_bound S A
  exact Nat.lt_of_le_of_lt (Nat.le_trans (nodup_size l a nd
    (fun x hx => c x (targets x hx))) h) googol

theorem finite_limit :
    ¬ ∀ k : Nat, ∃ (S : Paper) (A : Patch S) (l : List Box),
       l.Nodup ∧ k ≤ l.length ∧ ∀ d ∈ l, Tileable S A d := by
  intro h
  obtain ⟨S,A,l,nd,m,u⟩ := h (10^100)
  exact Nat.not_lt_of_le m (all_boxes S A l nd u)

#print axioms all_boxes
#print axioms finite_limit
end Nets.Grid
