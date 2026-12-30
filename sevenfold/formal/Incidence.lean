import Universal

/-! From a list of oriented sides of all the paper squares to the seam list.
    No cut pairing, label, tree, or angle deficit is supplied by a target.
    Each side is read counterclockwise around its own paper square. -/
namespace Nets.Grid
open Rim

structure Patch (S : Paper) where
  n : Nat
  src : Nat → S.V
  dst : Nat → S.V
  inner : Nat
  core : Nat → S.V
  edge : ∀ i, i<n → S.edge (src i) (dst i)
  simple : ∀ s i j, i<S.P → j<S.P → S.slot s i=S.slot s j → i=j
  turn : ∀ i, -1 ≤ S.w i ∧ S.w i ≤ 1
  occurs : ∀ s i, i<S.P → ∃ j, j<n ∧ src j=S.slot s i ∧ dst j=S.slot s (i+1)
  free : ∀ s i j, i<S.P → j<n → src j=S.slot s (i+1) → dst j≠S.slot s i
  cases : ∀ s j, j<n →
    (∃ i, i<S.P ∧ src j=S.slot s i ∧ dst j=S.slot s (i+1)) ∨
    (∃ i, i<n ∧ src i=dst j ∧ dst i=src j)
  interior : ∀ s x, ¬ onRim S s x → ∃ j, j<inner ∧ core j=x
  quadrants : ∀ s (a : S.V → Int),
    tally n (fun i => a (src i)) =
      tally S.P (fun i => mass S.w s i * a (S.slot s i)) +
      4 * tally inner (fun j => a (core j))

def indicator (p q : Pt) : Int := if p=q then 1 else 0

/-- These are consequences of a single covering by closed unit squares.
    A surface unit edge is used in each direction exactly once. -/
structure Cover {S : Paper} (A : Patch S) (d : Box) (π : S.V → Pt) : Prop where
  solid : SolidMap S d π
  nonzero : ∀ i, i<A.n → π (A.src i)≠π (A.dst i)
  injective : ∀ i j, i<A.n → j<A.n →
    π (A.src i)=π (A.src j) → π (A.dst i)=π (A.dst j) → i=j
  reverse : ∀ i, i<A.n → ∃ j, j<A.n ∧
    π (A.src j)=π (A.dst i) ∧ π (A.dst j)=π (A.src i)
  link : ∀ x, tally A.n (fun i => indicator (π (A.src i)) (π x)) =
    if corner d (π x) then 3 else 4

variable {S : Paper} {A : Patch S} {d : Box} {π : S.V → Pt} {s : Int} {P : Nat}

/-- Every oriented boundary edge has an oppositely oriented mate. -/
def Opp (S : Paper) (π : S.V → Pt) (s : Int) (i j : Nat) :=
  π (S.slot s j)=π (S.slot s (i+1)) ∧ π (S.slot s (j+1))=π (S.slot s i)

theorem Opp.swap {i j : Nat} (h : Opp S π s i j) : Opp S π s j i :=
  ⟨h.2.symm,h.1.symm⟩

theorem Cover.mate (v : Cover A d π) (s : Int) (i : Nat) (l : i<S.P) :
    ∃ j, j<S.P ∧ Opp S π s i j := by
  obtain ⟨k,a,h,t⟩ := A.occurs s i l
  obtain ⟨q,b,c,e⟩ := v.reverse k a
  rcases A.cases s q b with ⟨j,m,u,w⟩ | ⟨j,m,u,w⟩
  · exact ⟨j,m,by unfold Opp; rw [← u,← w,← t,← h]; exact ⟨c,e⟩⟩
  · have eq := v.injective j k m a (by rw [u,e]) (by rw [w,c])
    subst j
    exact (A.free s i q l b (w.symm.trans t) (u.symm.trans h)).elim

theorem Cover.unique (v : Cover A d π) {i j k : Nat} (a : j<S.P) (b : k<S.P)
    (x : Opp S π s i j) (y : Opp S π s i k) : j=k := by
  obtain ⟨l,p,f,g⟩ := A.occurs s j a
  obtain ⟨m,q,t,u⟩ := A.occurs s k b
  have e := v.injective l m p q (by rw [f,t,x.1,y.1]) (by rw [g,u,x.2,y.2])
  subst m
  exact A.simple s j k a b (f.symm.trans t)

theorem Cover.noLoop (v : Cover A d π) {i : Nat} (l : i<S.P) (x : Opp S π s i i) :
    False := by
  obtain ⟨k,m,p,q⟩ := A.occurs s i l
  have e : π (A.src k)=π (A.dst k) := by rw [p,q]; exact x.1
  exact v.nonzero k m e

structure Arcs (S : Paper) (π : S.V → Pt) (s : Int) (m : Nat → Nat) : Prop where
  small : ∀ i, i<S.P → m i<S.P
  invol : ∀ i, i<S.P → m (m i)=i
  diff : ∀ i, i<S.P → m i≠i
  across : ∀ i, i<S.P → π (S.slot s (i+1))=π (S.slot s (m i))

theorem Cover.arcs (v : Cover A d π) (s : Int) : ∃ m, Arcs S π s m := by
  classical
  have ex : ∀ i, ∃ j, i<S.P → j<S.P ∧ Opp S π s i j := by
    intro i
    by_cases l : i<S.P
    · obtain ⟨j,h⟩ := v.mate s i l
      exact ⟨j,fun _ => h⟩
    · exact ⟨0,fun k => (l k).elim⟩
  let m := fun i => Classical.choose (ex i)
  have spec : ∀ i, i<S.P → m i<S.P ∧ Opp S π s i (m i) :=
    fun i => Classical.choose_spec (ex i)
  refine ⟨m,fun i h => (spec i h).1,?_,?_,fun i h => (spec i h).2.1.symm⟩
  · intro i h
    have u := spec i h
    have r := spec _ u.1
    exact v.unique r.1 h r.2 u.2.swap
  · intro i h e
    have x := (spec i h).2
    rw [e] at x
    exact v.noLoop h x

theorem maxIndex {n : Nat} (p : Nat → Prop) (ex : ∃ i, i<n ∧ p i) :
    ∃ i, i<n ∧ p i ∧ ∀ j, j<n → p j → j≤i := by
  induction n with
  | zero => obtain ⟨i,h,_⟩ := ex; omega
  | succ n ih =>
    by_cases a : p n
    · exact ⟨n,by omega,a,by intro j h _; omega⟩
    · obtain ⟨j,h,k⟩ := ex
      have nj : j≠n := by intro e; exact a (e ▸ k)
      obtain ⟨i,l,t,r⟩ := ih ⟨j,by omega,k⟩
      refine ⟨i,by omega,t,?_⟩
      intro u ul h
      have ne : u≠n := by intro e; exact a (e ▸ h)
      exact r u (by omega) h

structure Labels (S : Paper) (π : S.V → Pt) (s : Int) (l : Nat → Nat) : Prop where
  bound : ∀ i, i<S.P → l i<S.P
  latest : ∀ i, i<S.P → i≤l i
  same : ∀ i, i<S.P → π (S.slot s i) = π (S.slot s (l i))
  classEq : ∀ i j, i<S.P → j<S.P → π (S.slot s i)=π (S.slot s j) → l i=l j

theorem labels (S : Paper) (π : S.V → Pt) (s : Int) : ∃ l, Labels S π s l := by
  classical
  let L := fun p : Pt => fun i => π (S.slot s i) = p
  have ex : ∀ p : Pt, ∃ j, (∃ i, i<S.P ∧ L p i) →
       j<S.P ∧ L p j ∧ ∀ k, k<S.P → L p k → k≤j := by
    intro p
    by_cases h : ∃ i, i<S.P ∧ L p i
    · obtain ⟨j,f⟩ := maxIndex _ h
      exact ⟨j,fun _ => f⟩
    · exact ⟨0,fun e => (h e).elim⟩
  let a := fun p => Classical.choose (ex p)
  let v := fun i => π (S.slot s i)
  have ok := fun i (h : i<S.P) => Classical.choose_spec (ex (v i)) ⟨i,h,rfl⟩
  refine ⟨fun i => a (v i),fun i h => (ok i h).1,
    fun i h => (ok i h).2.2 i h rfl,fun i h => (ok i h).2.1.symm,?_⟩
  intro i j _ _ e
  exact congrArg a e

end Nets.Grid
