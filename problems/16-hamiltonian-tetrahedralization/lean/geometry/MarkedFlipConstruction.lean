import MarkedFlipEval

/-!
The full marked traversal with an exported choice of hosts, a partition
of the input cone, and a per-cell evaluation equation for the output.
The assumptions agree with the cycle-to-traversal theorem. In particular
disjointness and the block ordering are conclusions.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {ι : Type} {Q : Finset Space} {p a b c : Space} {R : HullRows Q ι} {u : ι}
    {T : Finset (Finset Space)} {k : ℕ} {C : Fin (k+2) → Finset Space}

def inMark (p : Space) (C : Fin (k+2) → Finset Space) (i : Fin k) :=
  insert p (cycleEdge C i.castSucc)

def outMark (p : Space) (C : Fin (k+2) → Finset Space) (i : Fin k) :=
  insert p (cycleEdge C i.succ)

abbrev HostCells (p : Space) (C : Fin (k+2) → Finset Space) := coned p (visits C)

abbrev MissedCells (p : Space) (T : Finset (Finset Space)) (C : Fin (k+2) → Finset Space) :=
  coned p (enumerateOmissions T C)

theorem ContactFacet.mark {A S : Finset Space} (h : ContactFacet A S) : BoundaryMark A S := by
  obtain ⟨L,d,le,⟨q,_,below⟩,sectionEq⟩ := h.support
  have tight : ∀ v ∈ S, L v = d := by
    intro v hv
    have mem := subset_convexHull ℝ (S : Set Space) hv
    rw [← sectionEq] at mem
    exact mem.2
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by rw [h.three]; decide)
  refine ⟨L,d,tight,fun y hy => le y (subset_convexHull ℝ _ hy),v+(v-q),?_⟩
  rw [map_add,map_sub,tight v hv]
  exact lt_add_of_pos_right _ (sub_pos.mpr below)

/-- Erasing the opening gives exactly the input types needed by the
selected allocation, with the projected crossing on the same pair. -/
theorem DualCycle.inputs [Fintype ι] (cycle : DualCycle T {a,b,c} C)
    (s : Stacked p R u) (full : affineSpan ℝ (Q : Set Space) = ⊤) (op : Opening R u {a,b,c})
    (base : SurfaceAway R u (↑(T.erase {a,b,c}) : Set (Finset Space))) (inc : SideIncidence T)
    (first : cycleEdge C 0 = {a,c}) (last : cycleEdge C (Fin.last k) = {b,c}) :
    MarkedPath p (insert p Q) (HostCells p C) (MissedCells p T C) (inMark p C) (outMark p C)
      {p,a,c} {p,b,c} ∧
    ConeMesh p (insert p Q) (oldCells (HostCells p C) (MissedCells p T C)) ∧
    ∀ i j, CrossIn (Stacked.project p R u) (visits C i) (enumerateOmissions T C j) →
      FreePair p (HostCells p C i) (MissedCells p T C j) := by
  let H := visits C
  let D := enumerateOmissions T C
  have old : SurfaceAway R u (oldCells H D) := by
    dsimp only [H,D]
    rw [cycle.partition]
    exact base
  have len := cycle.length
  have pos : 0 < k := by omega
  have far := s.far old ⟨_,host_mem H D ⟨0,pos⟩⟩
  have ch : Function.Injective (HostCells p C) := fun i j h =>
    cycle.injective (far.erase (host_mem H D i) (host_mem H D j) h)
  have cd : Function.Injective (MissedCells p T C) := by
    intro i j h
    have same : D i = D j := far.erase (omission_mem H D i) (omission_mem H D j) h
    exact (omitted T C).equivFin.symm.injective (Subtype.ext same)
  have dis (j i) : MissedCells p T C j ≠ HostCells p C i := by
    intro h
    have eq := far.erase (omission_mem H D j) (host_mem H D i) h
    exact (Finset.mem_filter.mp ((omitted T C).equivFin.symm j).property).2
      ((cycle.split _).mpr (.inr ⟨i,eq.symm⟩))
  have two (i : Fin k) := far.turn (host_mem H D i)
    (cycle.turns inc i).1 (cycle.turns inc i).2.1 (cycle.turns inc i).2.2
  obtain ⟨start,finish⟩ := cycle.contacts s full op base first last
  refine ⟨⟨pos,ch,cd,dis,fun i => (two i).1,fun i => (two i).2.1,fun i => (two i).2.2,
      ?_,?_,?_,start.mark,finish.mark⟩,?_,?_⟩
  · intro i j h
    exact congrArg (coned p (cycleEdge C)) (show i.succ = j.castSucc from Fin.ext h)
  · intro i h
    rw [inMark,show i.castSucc = 0 from Fin.ext h,first]
  · intro i h
    rw [outMark,show i.succ = Fin.last k from Fin.ext h,last]
  · have all : oldCells (HostCells p C) (MissedCells p T C) =
        (fun X : Finset Space => insert p X) '' oldCells H D := by
      rw [oldCells,oldCells,Set.image_union,← Set.range_comp,← Set.range_comp]
      rfl
    rw [all]
    exact far.cones
  · intro i j cross
    apply far.free_pair (host_mem H D i) (omission_mem H D j) _ cross
    intro v hv ne
    obtain ⟨t,ht,_,eq⟩ := (s.projection ((Finset.mem_insert.mp hv).resolve_left ne)).1
    exact ⟨t,ht,eq⟩

/-- Every output cell has a unique local position. -/
theorem Assembly.locate {m : ℕ} {A I O : Finset Space} {H E F : Fin k → Finset Space}
    {D : Fin m → Finset Space} {f : Fin m → Fin k} {B : Fin k → Piece p}
    {t : Fin (Size B) → Finset Space} (assembly : Assembly A H D E F I O f B t)
    (q : Fin (Size B)) :
    ∃! x : Order.Index (lengths B), slot B x.1 x.2 = q ∧ t q = (B x.1).cells x.2 := by
  obtain ⟨i,j,rfl⟩ := slot_surjective B q
  refine ⟨⟨i,j⟩,⟨rfl,assembly.eval i j⟩,?_⟩
  intro x hx
  exact Order.position_injective (lengths B) hx.1

/-- The strengthened conclusion exports the host map f, the blocks B
and the actual traversal t together. Assembly.allocation gives the
typed Allocation. Assembly.disjoint is disjointness of the original
cell pairs. Assembly.eval reads off each local cell of t at the index
given by slot_val. Assembly.changed and Assembly.kept identify the
two allowed replacement orders and every unchanged tetrahedron. -/
theorem traversal_with_allocation [Fintype ι] (s : Stacked p R u)
    (V : IsVertexSet Q) (op : Opening R u {a,b,c})
    (base : SurfaceAway R u (↑(T.erase {a,b,c}) : Set (Finset Space)))
    (inc : SideIncidence T) (cycle : DualCycle T {a,b,c} C)
    (first : cycleEdge C 0 = {a,c}) (last : cycleEdge C (Fin.last k) = {b,c})
    (free : ∀ X ∈ T, X ∉ range C → ∃ Y ∈ range C, CrossIn (Stacked.project p R u) Y X) :
    IsVertexSet (insert p Q) ∧
    ContactFacet (insert p Q) {p,a,c} ∧ ContactFacet (insert p Q) {p,b,c} ∧
    ∃ (f : Fin (omitted T C).card → Fin k) (B : Fin k → Piece p)
      (t : Fin (Size B) → Finset Space),
      (∀ j, CrossIn (Stacked.project p R u) (visits C (f j)) (enumerateOmissions T C j)) ∧
      Assembly (insert p Q) (HostCells p C) (MissedCells p T C) (inMark p C) (outMark p C)
        {p,a,c} {p,b,c} f B t ∧
      (∀ v ∈ insert p Q, ∃ j, v ∈ t j) ∧
      Size B = (T.erase {a,b,c}).card + (Finset.univ.filter (fun i => (B i).size = 3)).card ∧
      (T.erase {a,b,c}).card ≤ Size B ∧ Size B ≤ (T.erase {a,b,c}).card + (omitted T C).card := by
  have W := op.vertex_set s V
  obtain ⟨left,right⟩ := cycle.contacts s V.1 op base first last
  obtain ⟨path,mesh,lift⟩ := cycle.inputs s V.1 op base inc first last
  have neighbor (j : Fin (omitted T C).card) :
      ∃ i, CrossIn (Stacked.project p R u) (visits C i) (enumerateOmissions T C j) := by
    have hit : enumerateOmissions T C j ∈ T ∧ enumerateOmissions T C j ∉ range C :=
      Finset.mem_filter.mp ((omitted T C).equivFin.symm j).property
    obtain ⟨Y,hy,cross⟩ := free _ hit.1 hit.2
    rcases (cycle.split Y).mp hy with e | ⟨i,rfl⟩
    · subst Y
      have outside : enumerateOmissions T C j ∈ T.erase {a,b,c} :=
        Finset.mem_erase.mpr ⟨fun h => hit.2 ((cycle.split _).mpr (.inl h)),hit.1⟩
      exact (op.no_cross s base outside cross).elim
    · exact ⟨i,cross⟩
  let f := fun j => Classical.choose (neighbor j)
  have cross (j) := Classical.choose_spec (neighbor j)
  obtain ⟨B,t,assembled⟩ := path.assemble_choice (f := f) mesh (fun j => lift (f j) j (cross j))
  refine ⟨W,left,right,f,B,t,cross,assembled,fun _ h => vertices_used W assembled.mesh h,?_⟩
  rw [cycle.count]
  exact ⟨assembled.count,assembled.bounds⟩

#print axioms Assembly.locate
#print axioms traversal_with_allocation

end PolytopeGeometry.MarkedFlip
