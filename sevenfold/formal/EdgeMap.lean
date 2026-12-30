
import Surface

/-! Main theorem for edge-to-edge nets. The input only specifies the paper
    incidences and an exact cover of the directed unit edges of the target.
    The angle budget, cut pairing, tree, and dimensions from a gluing are
    all handled inside this formalization. -/
namespace Nets.Grid
open Rim

structure EdgeMap {S : Paper} (A : Patch S) (d : Box) (π : S.V → Pt) : Prop where
  sorted : Sorted d
  sameArea : Grid.area d=S.area
  surfacePt : ∀ v, surface d (π v)
  adjacent : ∀ a b, S.edge a b → unitEdge d (π a) (π b)
  unique : ∀ i j, i<A.n → j<A.n →
    π (A.src i)=π (A.src j) → π (A.dst i)=π (A.dst j) → i=j
  onto : ∀ p q, unitEdge d p q →
    ∃ i, i<A.n ∧ π (A.src i)=p ∧ π (A.dst i)=q

variable {S : Paper} {A : Patch S} {d : Box} {π : S.V → Pt}

def arrows (A : Patch S) (π : S.V → Pt) (p q : Pt) (i : Nat) :=
  if π (A.src i)=p ∧ π (A.dst i)=q then (1:Int) else 0

theorem EdgeMap.one (v : EdgeMap A d π) {p q : Pt} (e : unitEdge d p q) :
    tally A.n (arrows A π p q)=1 := by
  obtain ⟨j,lj,h,k⟩ := v.onto p q e
  refine Eq.trans (tally.ext ?_) ((tally.unique j 1).trans (if_pos lj))
  intro i li
  have eq : π (A.src i)=p ∧ π (A.dst i)=q ↔ j=i := by
    constructor
    · rintro ⟨a,b⟩
      exact v.unique _ _ lj li (h.trans a.symm) (k.trans b.symm)
    · intro c; rw [← c]; exact ⟨h,k⟩
  simp only [arrows,eq]

def outList (A : Patch S) (π : S.V → Pt) (p : Pt) : List Pt → Nat → Int
  | [],_ => 0
  | q::u,i => arrows A π p q i+outList A π p u i

theorem EdgeMap.count (v : EdgeMap A d π) (p : Pt) (l : List Pt)
    (e : ∀ q∈l, unitEdge d p q) :
    tally A.n (outList A π p l) = l.length := by
  induction l with
  | nil => exact tally.zero _
  | cons q u ih =>
    have a := v.one (e q (by simp))
    have b := ih (fun x hx => e x (by simp [hx]))
    have t : outList A π p (q::u) =
        fun i => arrows A π p q i+outList A π p u i := by
      funext i
      exact rfl
    rw [t,tally.add,a,b,List.length_cons]
    omega

theorem outList_eq (A : Patch S) (π : S.V → Pt) (p : Pt) (l : List Pt)
    (nd : l.Nodup) (i : Nat) :
    outList A π p l i =
      if π (A.src i)=p ∧ π (A.dst i)∈l then 1 else 0 := by
  induction l with
  | nil => simp [outList]
  | cons q u ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [outList,ih b]
    by_cases e : π (A.dst i)=q
    · simp [arrows,e,a]
    · simp [arrows,e]

theorem EdgeMap.tally (v : EdgeMap A d π) (x : S.V) :
    Nets.tally A.n (fun i => indicator (π (A.src i)) (π x)) =
      if corner d (π x) then 3 else 4 := by
  have f := v.surfacePt x
  have l := stars_length v.sorted f
  have u := v.count (π x) (stars d (π x)) (fun q h => (star_edge f.1).mp h)
  rw [l] at u
  have t : Nets.tally A.n (fun i => indicator (π (A.src i)) (π x)) =
      Nets.tally A.n (outList A π (π x) (stars d (π x))) := by
    apply Nets.tally.ext
    intro i h
    rw [outList_eq _ _ _ _ (stars_unique _ _)]
    by_cases e : π (A.src i)=π x
    · have u := v.adjacent _ _ (A.edge i h)
      rw [e] at u
      simp [indicator,e,(star_edge f.1).mpr u]
    · simp [indicator,e]
  rw [t,u]
  split <;> rfl

theorem EdgeMap.solid (v : EdgeMap A d π) : SolidMap S d π := by
  obtain ⟨a,b,c⟩ := v.sorted
  refine ⟨v.sorted,v.sameArea,fun i j h => (v.adjacent i j h).close.1,?_,?_,?_⟩
  · intro i h
    have e : unitEdge d (east i) (east (i+1)) := by
      refine ⟨?_,?_,Or.inl ?_⟩ <;>
        simp [inBox,east,stepX,nextTo,axis] <;> omega
    obtain ⟨k,l,t,u⟩ := v.onto _ _ e
    exact ⟨_,_,A.edge _ l,t,u⟩
  · intro i h
    have e : unitEdge d (north i) (north (i+1)) := by
      refine ⟨?_,?_,Or.inr (Or.inl ?_)⟩ <;>
        simp [inBox,north,stepY,nextTo,axis] <;> omega
    obtain ⟨k,l,t,u⟩ := v.onto _ _ e
    exact ⟨_,_,A.edge _ l,t,u⟩
  · intro p hp
    have f : surface d p := by
      unfold surface inBox
      refine ⟨?_,Or.inl hp.1⟩
      unfold corner axis at hp
      omega
    have u := stars_length v.sorted f
    rw [if_pos hp] at u
    cases eq : stars d p with
    | nil => simp [eq] at u
    | cons q t =>
      have e := (star_edge (q:=q) f.1).mp (by rw [eq]; simp)
      obtain ⟨k,l,t',_⟩ := v.onto _ _ e
      exact ⟨_,t'⟩

theorem EdgeMap.cover (v : EdgeMap A d π) : Cover A d π := by
  refine ⟨v.solid,fun i h => (v.adjacent _ _ (A.edge i h)).close.2,v.unique,?_,v.tally⟩
  intro i hi
  exact v.onto _ _ (v.adjacent _ _ (A.edge i hi)).swap

def Net (S : Paper) (A : Patch S) (d : Box) := ∃ π, EdgeMap A d π

theorem uniform_limit (S : Paper) (A : Patch S) (l : List Box)
    (distinct : l.Nodup) (targets : ∀ d ∈ l, Net S A d) :
    l.length < 10^100 := by
  apply all_boxes S A l distinct
  intro d h
  obtain ⟨π,v⟩ := targets _ h
  exact ⟨π,v.cover⟩

/-- For some positive k, every paper has fewer than k distinct cuboids. -/
theorem negative_answer :
    ∃ k : Nat, 0<k ∧ ∀ (S : Paper) (A : Patch S) (l : List Box),
      l.Nodup → (∀ d ∈ l, Net S A d) → l.length < k :=
  ⟨10^100,by decide,uniform_limit⟩

#print axioms uniform_limit
#print axioms negative_answer
end Nets.Grid

