import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Nontrivial.Basic

/-! Two-sided propagation of a partial matching of missing paths.
The two maps to the set of middle events are surjective. This
expresses precisely that each event meets both sides. -/
namespace IrvingLeather.Crossing

variable {X Y K : Type*}

def Sparse (P : X → X → Prop) : Prop :=
  (∀ x y z, ¬P x y → ¬P x z → y = z) ∧
  (∀ x y z, ¬P y x → ¬P z x → y = z)

def through (P : X → X → Prop) (l : X → K) (r : Y → K)
    (Q : Y → Y → Prop) (i : X) (j : Y) : Prop :=
  ∃ x y, P i x ∧ l x = r y ∧ Q y j

variable {P : X → X → Prop} {Q : Y → Y → Prop} {l : X → K} {r : Y → K}

lemma dual (h : Sparse P) : Sparse (fun a b => P b a) := ⟨h.2, h.1⟩

lemma finds [Nontrivial X] (h : Sparse P) (i : X) : ∃ x, P i x := by
  obtain ⟨x,y,ne⟩ := exists_pair_ne X
  by_cases a : P i x
  · exact ⟨x,a⟩
  by_cases b : P i y
  · exact ⟨y,b⟩
  exact False.elim (ne (h.1 i x y a b))

lemma opposite {i : X} {j : Y} :
    through P l r Q i j ↔
    through (fun a b => Q b a) r l (fun a b => P b a) j i := by
  constructor
  · rintro ⟨x,y,p,e,q⟩
    exact ⟨y,x,q,e.symm,p⟩
  · rintro ⟨y,x,q,e,p⟩
    exact ⟨x,y,p,e.symm,q⟩

theorem unique_end [Nontrivial X] (p : Sparse P) (q : Sparse Q)
    (onto : Function.Surjective r) {i : X} {j k : Y}
    (a : ¬through P l r Q i j) (b : ¬through P l r Q i k) : j = k := by
  obtain ⟨x,h⟩ := finds p i
  obtain ⟨y,e⟩ := onto (l x)
  exact q.1 y j k (fun z => a ⟨x,y,h,e.symm,z⟩)
    (fun z => b ⟨x,y,h,e.symm,z⟩)

theorem unique_start [Nontrivial Y] (p : Sparse P) (q : Sparse Q)
    (onto : Function.Surjective l) {i k : X} {j : Y}
    (a : ¬through P l r Q i j) (b : ¬through P l r Q k j) : i = k :=
  unique_end (dual q) (dual p) onto (r := l) (l := r) (i := j)
    (fun h => a (opposite.mpr h)) (fun h => b (opposite.mpr h))

/-- A path on the same side always exists with at least three lines. -/
theorem same_side {R : X → X → Prop} (p : Sparse P) (q : Sparse R)
    (a b c : X) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (i j : X) : through P l l R i j := by
  by_contra h
  have bad : ∀ x, P i x → ¬R x j := fun x t u => h ⟨x,x,t,rfl,u⟩
  by_cases t : P i a
  · have f : ¬P i b := fun u => ab (q.2 j a b (bad a t) (bad b u))
    have g : ¬P i c := fun u => ac (q.2 j a c (bad a t) (bad c u))
    exact bc (p.1 i b c f g)
  · have f : P i b := by
      by_contra u
      exact ab (p.1 i a b t u)
    have g : P i c := by
      by_contra u
      exact ac (p.1 i a c t u)
    exact bc (q.2 j b c (bad b f) (bad c g))

/-- A failure across the halves has two distinct middle events.
One meets just x on the input side and the other just y on
the output side. Both smaller failures are required. -/
theorem two_events [Nontrivial X] [Nontrivial Y] (p : Sparse P) (q : Sparse Q)
    (left : Function.Surjective l) (right : Function.Surjective r)
    {i : X} {j : Y} (miss : ¬through P l r Q i j) :
    ∃ x y, ¬P i x ∧ ¬Q y j ∧ l x ≠ r y ∧
      (∀ u, u ≠ x → l u = r y) ∧ (∀ v, v ≠ y → r v = l x) := by
  obtain ⟨u,hu⟩ := finds p i
  obtain ⟨y,ey⟩ := right (l u)
  have fy : ¬Q y j := fun t => miss ⟨u,y,hu,ey.symm,t⟩
  obtain ⟨v,hv⟩ := finds (dual q) j
  change Q v j at hv
  obtain ⟨x,ex⟩ := left (r v)
  have fx : ¬P i x := fun t => miss ⟨x,v,t,ex,hv⟩
  refine ⟨x,y,fx,fy,?_,?_,?_⟩
  · intro e
    exact miss ⟨u,v,hu,ey.symm.trans (e.symm.trans ex),hv⟩
  · intro w ne
    obtain ⟨z,ez⟩ := right (l w)
    by_cases h : P i w
    · have fz : ¬Q z j := fun a => miss ⟨w,z,h,ez.symm,a⟩
      exact ez.symm.trans (congrArg r (q.2 j z y fz fy))
    exact False.elim (ne (p.1 i w x h fx))
  · intro w ne
    obtain ⟨z,ez⟩ := left (r w)
    by_cases h : Q w j
    · have fz : ¬P i z := fun a => miss ⟨z,w,a,ez,h⟩
      exact ez.symm.trans (congrArg l (p.1 i z x fz fx))
    exact False.elim (ne (q.2 j w y h fy))

#print axioms unique_end
#print axioms unique_start
#print axioms same_side
#print axioms two_events
end IrvingLeather.Crossing
