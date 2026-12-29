import MarkedFlipSelection

/-!
After deleting the prescribed facet from the cycle, let H list the
visited cones in order and D list the omissions in any order. Every
omission may choose any visited neighbor across a free side. The proof
shows that the choices are automatically injective, constructs the
oriented replacements and retained cells, and invokes assembly.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {k m : ℕ}

def oldCells (H : Fin k → Finset Space) (D : Fin m → Finset Space) : Set (Finset Space) :=
  range H ∪ range D

/-- The old host order with its two marked end contacts. The order
turns through different lateral faces at each host, including its ends. -/
structure MarkedPath (p : Space) (A : Finset Space) (H : Fin k → Finset Space)
    (D : Fin m → Finset Space) (E F : Fin k → Finset Space) (I O : Finset Space) : Prop where
  positive : 0 < k
  hosts : Function.Injective H
  omissions : Function.Injective D
  separate : ∀ j i, D j ≠ H i
  entry : ∀ i, Lateral p (H i) (E i)
  exit : ∀ i, Lateral p (H i) (F i)
  turn : ∀ i, E i ≠ F i
  link : ∀ i j : Fin k, i.val + 1 = j.val → F i = E j
  first : ∀ i : Fin k, i.val = 0 → E i = I
  last : ∀ i : Fin k, i.val + 1 = k → F i = O
  start : BoundaryMark A I
  finish : BoundaryMark A O

variable {p : Space} {A I O : Finset Space}
    {H E F : Fin k → Finset Space} {D : Fin m → Finset Space}
    {f : Fin m → Fin k} {B : Fin k → Piece p}

theorem host_mem (H : Fin k → Finset Space) (D : Fin m → Finset Space) (i : Fin k) :
    H i ∈ oldCells H D := Or.inl (Set.mem_range_self i)

theorem omission_mem (H : Fin k → Finset Space) (D : Fin m → Finset Space) (j : Fin m) :
    D j ∈ oldCells H D := Or.inr (Set.mem_range_self j)

/-- An omitted neighbor cannot occupy either used side. At a path end
that side is on the rim. Otherwise it already has two visited owners. -/
theorem MarkedPath.unused (path : MarkedPath p A H D E F I O) (i : Fin k) (j : Fin m)
    (S : Finset Space) (side : SharedSide p (oldCells H D) (H i) (D j) S)
    (interior : ¬ BoundaryMark A S) : S ≠ E i ∧ S ≠ F i := by
  constructor
  · intro e
    by_cases hi : i.val = 0
    · apply interior
      rw [e, path.first i hi]
      exact path.start
    let a : Fin k := ⟨i.val - 1, by omega⟩
    have prev : a.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
    have sub : S ⊆ H a := by
      rw [e, ← path.link a i prev]
      exact (path.exit a).sub
    rcases side.only (H a) (host_mem H D a) sub with h | h
    · have := path.hosts h
      omega
    · exact path.separate j a h.symm
  · intro e
    by_cases hi : i.val + 1 = k
    · apply interior
      rw [e, path.last i hi]
      exact path.finish
    let a : Fin k := ⟨i.val + 1, by omega⟩
    have succ : i.val + 1 = a.val := rfl
    have sub : S ⊆ H a := by
      rw [e, path.link i a succ]
      exact (path.entry a).sub
    rcases side.only (H a) (host_mem H D a) sub with h | h
    · have := path.hosts h
      omega
    · exact path.separate j a h.symm

/-- Select a host for every omission. Distinct choices of omitted
cells cannot collide, even if the omitted cells themselves are adjacent. -/
theorem MarkedPath.assign (path : MarkedPath p A H D E F I O)
    (mesh : ConeMesh p A (oldCells H D)) (free : ∀ j, ∃ i, FreePair p (H i) (D j)) :
    ∃ f : Fin m → Fin k, Function.Injective f ∧
      ∀ j, ∃ B : Piece p, Replacement B (H (f j)) (D j) (E (f j)) (F (f j)) := by
  let g := fun j => Classical.choose (free j)
  have prep (j : Fin m) := mesh.prepare (host_mem H D (g j)) (omission_mem H D j)
    (Classical.choose_spec (free j)) (path.entry (g j)) (path.exit (g j))
    (path.turn (g j)) (path.unused (g j) j)
  refine ⟨g, ?_, fun j => (prep j).2⟩
  intro i j eq
  obtain ⟨S,s⟩ := (prep i).1
  obtain ⟨T,t⟩ := (prep j).1
  rw [← eq] at t
  exact path.omissions (s.unique t (omission_mem H D j) (path.separate j (g i)))

/-- The two old cells owned by a changed position are its host and
the unique omission sent to that host. A retained position owns one. -/
structure Allocation (H : Fin k → Finset Space) (D : Fin m → Finset Space)
    (E F : Fin k → Finset Space) (f : Fin m → Fin k) (B : Fin k → Piece p) : Prop where
  entry : ∀ i, (B i).enter = E i
  exit : ∀ i, (B i).leave = F i
  owns : ∀ i X, (B i).hasOld X ↔ X = H i ∨ ∃ j, f j = i ∧ X = D j
  count : ∀ i, (B i).skipped = if ∃ j, f j = i then 1 else 0

theorem MarkedPath.allocate (path : MarkedPath p A H D E F I O)
    (mesh : ConeMesh p A (oldCells H D)) (inj : Function.Injective f)
    (change : ∀ j, ∃ B : Piece p, Replacement B (H (f j)) (D j) (E (f j)) (F (f j))) :
    ∃ B : Fin k → Piece p, Allocation H D E F f B := by
  have one (i : Fin k) : ∃ W : Piece p, W.enter = E i ∧ W.leave = F i ∧
      (∀ X, W.hasOld X ↔ X = H i ∨ ∃ j, f j = i ∧ X = D j) ∧
      W.skipped = if ∃ j, f j = i then 1 else 0 := by
    by_cases used : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := used
      obtain ⟨W,h⟩ := change j
      refine ⟨W,h.first,h.last,?_,?_⟩
      · intro X
        rw [h.owns X]
        constructor
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr ⟨j,rfl,hx⟩
        · rintro (hx | ⟨a,ha,hx⟩)
          · exact Or.inl hx
          · exact Or.inr (hx.trans (congrArg D (inj ha)))
      · rw [if_pos (show ∃ a, f a = f j from ⟨j,rfl⟩), h.count]
    · obtain ⟨four,_,full,apex⟩ := mesh.tetra _ (host_mem H D i)
      have keep : Retained p (H i) (E i) (F i) :=
        ⟨four,full,apex,⟨(path.entry i).three,(path.entry i).sub⟩,
          ⟨(path.exit i).three,(path.exit i).sub⟩⟩
      refine ⟨.keep _ _ _ keep,rfl,rfl,?_,?_⟩
      · intro X
        have no : ¬ ∃ j, f j = i ∧ X = D j := fun ⟨j,hj,_⟩ => used ⟨j,hj⟩
        rw [or_iff_left no]
        exact eq_comm
      · rw [if_neg used]
        rfl
  let pieces := fun i => Classical.choose (one i)
  have atIndex (i) := Classical.choose_spec (one i)
  exact ⟨pieces,fun i => (atIndex i).1,fun i => (atIndex i).2.1,
    fun i => (atIndex i).2.2.1,fun i => (atIndex i).2.2.2⟩

theorem Allocation.sum (alloc : Allocation H D E F f B) (inj : Function.Injective f) :
    (∑ i, (B i).skipped) = m := by
  have hits : Finset.univ.filter (fun i => ∃ j, f j = i) = Finset.univ.image f := by
    ext i
    simp
  calc
    _ = ∑ i, if ∃ j, f j = i then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun i _ => alloc.count i)
    _ = ∑ _i ∈ Finset.univ.filter (fun i => ∃ j, f j = i), (1 : ℕ) := by
      rw [Finset.sum_filter]
    _ = m := by rw [hits]; simp [Finset.card_image_of_injective _ inj]

theorem Allocation.old (alloc : Allocation H D E F f B) {i : Fin k} {X : Finset Space}
    (hx : (B i).hasOld X) : X ∈ oldCells H D := by
  rcases (alloc.owns i X).mp hx with rfl | ⟨j,_,rfl⟩
  · exact host_mem H D i
  · exact omission_mem H D j

theorem Allocation.place (alloc : Allocation H D E F f B) {X : Finset Space}
    (hx : X ∈ oldCells H D) : ∃ i, (B i).hasOld X := by
  rcases hx with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨i,(alloc.owns i _).mpr (.inl rfl)⟩
  · exact ⟨f j,(alloc.owns _ _).mpr (.inr ⟨j,rfl,rfl⟩)⟩

theorem Allocation.unique (alloc : Allocation H D E F f B)
    (path : MarkedPath p A H D E F I O) {i j : Fin k} {X : Finset Space}
    (hi : (B i).hasOld X) (hj : (B j).hasOld X) : i = j := by
  rcases (alloc.owns i X).mp hi with xi | ⟨a,fa,xa⟩ <;>
    rcases (alloc.owns j X).mp hj with xj | ⟨b,fb,xb⟩
  · exact path.hosts (xi.symm.trans xj)
  · exact (path.separate b i (xb.symm.trans xi)).elim
  · exact (path.separate a j (xa.symm.trans xj)).elim
  · exact fa.symm.trans ((congrArg f (path.omissions (xa.symm.trans xb))).trans fb)

/-- The initial order has k visited positions and m omitted cells.
The new order covers the same solid, uses at most m additional cells
and has the two prescribed triangular contacts at its ends. -/
theorem MarkedPath.traversal (path : MarkedPath p A H D E F I O)
    (mesh : ConeMesh p A (oldCells H D)) (free : ∀ j, ∃ i, FreePair p (H i) (D j)) :
    ∃ (n : ℕ) (t : Fin n → Finset Space), HamiltonianMesh A t ∧ k + m ≤ n ∧ n ≤ k + m + m ∧
      (∀ j, j.val = 0 → I ⊆ t j) ∧ (∀ j, j.val + 1 = n → O ⊆ t j) := by
  obtain ⟨g,inj,replace⟩ := path.assign mesh free
  obtain ⟨blocks,h⟩ := path.allocate mesh inj replace
  have uses (i X) (hx : (blocks i).hasOld X) : X ⊆ A := (mesh.tetra _ (h.old hx)).2.1
  have fills : ∀ x ∈ convexHull ℝ (A : Set Space), ∃ i X, (blocks i).hasOld X ∧
      x ∈ convexHull ℝ (X : Set Space) := by
    intro x hx
    obtain ⟨X,hX,inX⟩ := mesh.covers x hx
    obtain ⟨i,hi⟩ := h.place hX
    exact ⟨i,X,hi,inX⟩
  have sep : ∀ i j, i ≠ j → (blocks i).Apart (blocks j) := by
    intro i j ne X hx Y hy
    refine ⟨mesh.meets X (h.old hx) Y (h.old hy),?_⟩
    intro e
    subst Y
    exact ne (h.unique path hx hy)
  have link (i j : Fin k) (step : i.val + 1 = j.val) :
      (blocks i).leave = (blocks j).enter :=
    (h.exit i).trans ((path.link i j step).trans (h.entry j).symm)
  obtain ⟨t,ordered,start,finish⟩ := assemble A blocks path.positive uses fills sep link
  have bound := count_bound blocks
  rw [h.sum inj] at bound
  refine ⟨_,t,ordered,bound.1,by omega,?_,?_⟩
  · intro j hj
    let i : Fin k := ⟨0,path.positive⟩
    have mem := start i j rfl hj
    rwa [h.entry i,path.first i rfl] at mem
  · intro j hj
    have pos := path.positive
    let i : Fin k := ⟨k-1,by omega⟩
    have atLast : i.val + 1 = k := by change k-1+1 = k; omega
    have mem := finish i j atLast hj
    rwa [h.exit i,path.last i atLast] at mem

/-- A witness for the marked case in the manuscript. After deleting F,
the two edges of the prescribed turn are the marks pAC and pBC. The
array of successive lateral triangles records the intervening steps. -/
theorem marked_case (a b c : Space) (mesh : ConeMesh p A (oldCells H D))
    (positive : 0 < k) (hosts : Function.Injective H) (omitted : Function.Injective D)
    (separate : ∀ j i, D j ≠ H i) (marks : Fin (k + 1) → Finset Space)
    (steps : ∀ i : Fin k, Lateral p (H i) (marks i.castSucc) ∧
      Lateral p (H i) (marks i.succ) ∧ marks i.castSucc ≠ marks i.succ)
    (first : marks 0 = {p,a,c}) (last : marks (Fin.last k) = {p,b,c})
    (rimA : BoundaryMark A {p,a,c}) (rimB : BoundaryMark A {p,b,c})
    (free : ∀ j, ∃ i, FreePair p (H i) (D j)) :
    ∃ (n : ℕ) (t : Fin n → Finset Space), HamiltonianMesh A t ∧ k + m ≤ n ∧ n ≤ k + m + m ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ t j) ∧
      (∀ j, j.val + 1 = n → ({p,b,c} : Finset Space) ⊆ t j) := by
  have path : MarkedPath p A H D (fun i => marks i.castSucc) (fun i => marks i.succ)
      {p,a,c} {p,b,c} := by
    refine ⟨positive,hosts,omitted,separate,fun i => (steps i).1,fun i => (steps i).2.1,
      fun i => (steps i).2.2,?_,?_,?_,rimA,rimB⟩
    · intro i j h
      exact congrArg marks (Fin.ext h)
    · intro i h
      exact (congrArg marks (show i.castSucc = 0 from Fin.ext h)).trans first
    · intro i h
      exact (congrArg marks (show i.succ = Fin.last k from Fin.ext h)).trans last
  exact path.traversal mesh free

#print axioms MarkedPath.assign
#print axioms MarkedPath.allocate
#print axioms MarkedPath.traversal
#print axioms marked_case

end PolytopeGeometry.MarkedFlip
