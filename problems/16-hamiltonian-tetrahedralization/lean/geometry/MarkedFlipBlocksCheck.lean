import MarkedFlipConstruction
import MarkedFlipTriangularCheck
import MarkedFlipProjectedExample

/-!
Independent uses of the exported assignment and cell equations. In the
mixed example two omissions are assigned to consecutive hosts, so the
test of disjointness is nonvacuous. The final check applies the theorem
directly to the closed triangular-opening cycle.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

namespace Check.Mixed

/-- Original cells of the two mixed pieces, indexed by host position
and then by the position within the old pair. -/
def oldAt (i j : Fin 2) := (![original right,original left] : Fin 2 → Fin 2 → Finset Space) i j

def H (i : Fin 2) := oldAt i 0
def D (i : Fin 2) := oldAt i 1
def E (i : Fin 2) := (row i).enter
def F (i : Fin 2) := (row i).leave

private theorem old_iff (i : Fin 2) (X : Finset Space) :
    (row i).hasOld X ↔ ∃ j, oldAt i j = X := by
  fin_cases i <;> exact Iff.rfl

theorem alloc : Allocation H D E F id row := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro i X
    rw [old_iff, Fin.exists_fin_two]
    simp only [id_eq,exists_eq_left,H,D]
    exact or_congr eq_comm eq_comm
  · intro i
    rw [if_pos (show ∃ j, id j = i from ⟨i,rfl⟩)]
    fin_cases i <;> rfl

private theorem apart {i j : Fin 2} (ne : i ≠ j) : (row i).Apart (row j) := by
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact sides
  · exact sides.symm
  · exact (ne rfl).elim

private theorem blocks_input : ConeMesh p region (oldCells H D) := by
  have all (X : Finset Space) :
      X ∈ oldCells H D ↔ (∃ i, original right i = X) ∨ ∃ i, original left i = X := by
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := alloc.place hx
      fin_cases i
      · exact .inl hi
      · exact .inr hi
    · rintro (h | h)
      · exact alloc.old (i := 0) h
      · exact alloc.old (i := 1) h
  constructor
  · intro X hx
    rcases (all X).mp hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨four,sub,span⟩ := changeR.old.tetra i
      exact ⟨four,Finset.Subset.trans sub sub_right,span,old_apex right i⟩
    · obtain ⟨four,sub,span⟩ := changeL.old.tetra i
      exact ⟨four,Finset.Subset.trans sub sub_left,span,old_apex left i⟩
  · intro x hx
    rcases two_hulls hx with h | h
    · rw [← changeR.old.covers] at h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨original right i,(all _).mpr (.inl ⟨i,rfl⟩),hi⟩
    · rw [← changeL.old.covers] at h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨original left i,(all _).mpr (.inr ⟨i,rfl⟩),hi⟩
  · intro X hx Y hy
    rcases (all X).mp hx with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases (all Y).mp hy with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact changeR.old.meets i j
    · exact (original_fit i j).1
    · exact (original_fit j i).1.symm
    · exact changeL.old.meets i j
  · intro X hx
    rcases (all X).mp hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨L,h⟩ := support_right i
      exact ⟨L,1,h⟩
    · obtain ⟨L,h⟩ := support_left i
      exact ⟨L,1,h⟩

private theorem own (i j : Fin 2) : (row i).hasOld (oldAt i j) :=
  (old_iff _ _).mpr ⟨j,rfl⟩

private theorem old_inj (i : Fin 2) : Function.Injective (oldAt i) := by
  fin_cases i
  · exact changeR.old.distinct
  · exact changeL.old.distinct

private theorem turn {q : Space} {P : FiveSite.Points} {n : ℕ} {u : Fin n → Finset Space}
    (ap : P 0 = q) (h : Exchange P u) :
    Lateral q (original P 0) (.pair P ap n u h : Piece q).enter ∧
    Lateral q (original P 0) (.pair P ap n u h : Piece q).leave ∧
    (.pair P ap n u h : Piece q).enter ≠ (.pair P ap n u h : Piece q).leave := by
  subst q
  refine ⟨⟨h.enter.three,(h.enter.before 0).mpr rfl,Finset.mem_insert_self _ _⟩,
    ⟨h.leave.three,(h.leave.before 0).mpr rfl,Finset.mem_insert_self _ _⟩,?_⟩
  intro e
  change ({P 0,P 1,P 3} : Finset Space) = {P 0,P 2,P 3} at e
  let j : Fin n := ⟨0,h.new.nonempty⟩
  have hit := (h.enter.after j).mpr rfl
  rw [e] at hit
  have eq := (h.leave.after j).mp hit
  change 0 = n - 1 at eq
  have := h.size
  omega

private theorem order : MarkedPath p region H D E F {p,a,c} {p,s,c} := by
  have cross (i j : Fin 2) (ne : i ≠ j) (u v) : oldAt i u ≠ oldAt j v :=
    (apart ne _ (own i u) _ (own j v)).2
  have each (i : Fin 2) : Lateral p (H i) (E i) ∧ Lateral p (H i) (F i) ∧ E i ≠ F i := by
    fin_cases i
    · exact turn rfl changeR
    · exact turn rfl changeL
  refine ⟨by decide,?_,?_,?_,fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2,
    ?_,?_,?_,rim_in,rim_out⟩
  · intro i j eq
    exact Classical.byContradiction fun ne => cross i j ne 0 0 eq
  · intro i j eq
    exact Classical.byContradiction fun ne => cross i j ne 1 1 eq
  · intro i j
    by_cases e : i = j
    · subst j
      exact fun h => (show (1 : Fin 2) ≠ 0 by decide) (old_inj i h)
    · exact cross i j e 1 0
  · intro i j step
    fin_cases i <;> fin_cases j <;> norm_num at step
    exact common_mark
  · intro i h
    rw [show i = 0 from Fin.ext h]
    exact right_ends.1
  · intro i h
    rw [show i = 1 by omega]
    exact left_ends.2

theorem assembled : Assembly region H D E F {p,a,c} {p,s,c} id row (flatten row) :=
  alloc.assemble order blocks_input Function.injective_id

theorem two_disjoint_pairs :
    Disjoint ({H 0,D 0} : Set (Finset Space)) {H 1,D 1} :=
  assembled.disjoint 0 1 (by decide)

/-- Read all five positions from the certificate, including both
cells across the join of the two changed blocks. -/
theorem two_orders :
    (∀ j : Fin 3, flatten row (slot row 0 j) = around right j) ∧
    (∀ j : Fin 2, flatten row (slot row 1 j) = switched left j) :=
  ⟨fun j => assembled.eval 0 j,fun j => assembled.eval 1 j⟩

theorem five_positions : Size row = 5 := by
  unfold Size
  simp [Fin.sum_univ_succ,lengths,row,pairR,pairL,Piece.size]

/-- The two evaluated blocks agree cell by cell with the previously
checked concrete five-tetrahedron list. -/
theorem same_order (i : Fin (Size row)) :
    flatten row i = chain (Fin.cast five_positions i) := by
  obtain ⟨b,j,rfl⟩ := slot_surjective row i
  fin_cases b
  · change Fin 3 at j
    have num : Fin.cast five_positions (slot row 0 j) = (⟨j.val,by omega⟩ : Fin 5) := by
      apply Fin.ext
      change (slot row 0 j).val = j.val
      rw [slot_val,show Finset.univ.filter (fun h : Fin 2 => h < 0) = ∅ by decide,
        Finset.sum_empty,zero_add]
    change flatten row (slot row 0 j) = chain (Fin.cast five_positions (slot row 0 j))
    rw [num,two_orders.1]
    fin_cases j <;> rfl
  · change Fin 2 at j
    have num : Fin.cast five_positions (slot row 1 j) = (⟨3+j.val,by omega⟩ : Fin 5) := by
      apply Fin.ext
      change (slot row 1 j).val = 3+j.val
      rw [slot_val,show Finset.univ.filter (fun h : Fin 2 => h < 1) = {0} by decide,
        Finset.sum_singleton]
      rfl
    change flatten row (slot row 1 j) = chain (Fin.cast five_positions (slot row 1 j))
    rw [num,two_orders.2]
    fin_cases j <;> rfl

#print axioms same_order
#print axioms assembled
#print axioms two_disjoint_pairs
#print axioms two_orders

end Check.Mixed

namespace Check.Triangular

/-- The closed triangular input admits an allocation tied to the
actual global order, with one old pair and three untouched positions. -/
theorem certified :
    ∃ (f : Fin (omitted data.triangles tour).card → Fin 4) (B : Fin 4 → Piece p)
      (t : Fin (Size B) → Finset Space),
      Assembly (insert p (FiveSite.vertices P)) (HostCells p tour)
        (MissedCells p data.triangles tour) (inMark p tour) (outMark p tour)
        {p,a,c} {p,b,c} f B t ∧ (∑ i, (B i).skipped) = 1 := by
  obtain ⟨_,_,_,f,B,t,_,h,_⟩ :=
    traversal_with_allocation stacked input_extreme front triangulation incidence cycle
      incoming outgoing every_omission
  refine ⟨f,B,t,h,?_⟩
  rw [h.allocation.sum h.injective,omitted_face,Finset.card_singleton]

#print axioms certified

end Check.Triangular

end PolytopeGeometry.MarkedFlip
