import MarkedFlipTraversal

/-!
Read the actual ownership and local order back from the typed allocation.
The proofs apply to every allocation, independently of any choice used
to construct it. An assigned position always has the host first in
the old pair and is exactly one of the two named changes.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip
open FiveSite

variable {p : Space} {P : Points} {n k m : ℕ} {t : Fin n → Finset Space}

/-- The two marks and the four preserved faces force the first
and last cells. If there is a third cell it omits only the apex. -/
theorem Exchange.order (x : Exchange P t) (apex : P 0 = p) :
    (∃ h : Exchange P (around P), Piece.pair P apex n t x = .pair P apex 3 (around P) h) ∨
    (∃ h : Exchange P (switched P), Piece.pair P apex n t x = .pair P apex 2 (switched P) h) := by
  obtain ⟨w,s,omits⟩ := x.omissions
  have first (j : Fin n) (hj : j.val = 0) : t j = cell P 2 := by
    have h := (x.enter.after j).mpr hj
    have k' := (x.otherLeft.after j).mpr hj
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · rw [cell_two]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h k' ⊢
      tauto
    · rw [(x.new.tetra j).1,cell_card s.inj]
  have last (j : Fin n) (hj : j.val = n - 1) : t j = cell P 1 := by
    have h := (x.leave.after j).mpr hj
    have k' := (x.otherRight.after j).mpr hj
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · rw [cell_one]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h k' ⊢
      tauto
    · rw [(x.new.tetra j).1,cell_card s.inj]
  rcases x.size with hn | hn
  · subst n
    have e : t = switched P := by
      rw [switched_cells]
      funext j
      fin_cases j
      · exact first 0 rfl
      · exact last 1 rfl
    subst t
    exact .inr ⟨x,rfl⟩
  · subst n
    have middle : t 1 = cell P 0 := by
      obtain ⟨i,hi,e⟩ := omits 1
      have left : i ≠ 2 := by
        intro h
        rw [h,← first 0 rfl] at e
        exact (show (1 : Fin 3) ≠ 0 by decide) (x.new.distinct e)
      have right : i ≠ 1 := by
        intro h
        rw [h,← last 2 rfl] at e
        exact (show (1 : Fin 3) ≠ 2 by decide) (x.new.distinct e)
      have h3 : i ≠ 3 := fun h => (not_le_of_gt s.host) (h ▸ hi.le)
      have h4 : i ≠ 4 := fun h => (not_le_of_gt s.neighbor) (h ▸ hi.le)
      have zero := (show ∀ z : Site, z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 4 → z = 0
        by decide) i right left h3 h4
      exact e.trans (congrArg (cell P) zero)
    have e : t = around P := by
      rw [around_cells]
      funext j
      fin_cases j
      · exact first 0 rfl
      · exact middle
      · exact last 2 rfl
    subst t
    exact .inl ⟨x,rfl⟩

variable {A I O : Finset Space} {H E F : Fin k → Finset Space} {D : Fin m → Finset Space}
    {f : Fin m → Fin k} {B : Fin k → Piece p}

/-- Both original tetrahedra, their orientation, and the exact
two- or three-cell replacement are recoverable for every omission. -/
def Changed (block : Piece p) (X Y : Finset Space) : Prop :=
  ∃ P : Points, ∃ apex : P 0 = p, original P 0 = X ∧ original P 1 = Y ∧
    ((∃ h : Exchange P (around P), block = .pair P apex 3 (around P) h) ∨
     (∃ h : Exchange P (switched P), block = .pair P apex 2 (switched P) h))

theorem Allocation.changed (h : Allocation H D E F f B) (path : MarkedPath p A H D E F I O)
    (j : Fin m) : Changed (B (f j)) (H (f j)) (D j) := by
  have count := h.count (f j)
  rw [if_pos (show ∃ a, f a = f j from ⟨j,rfl⟩)] at count
  have host := (h.owns (f j) _).mpr (Or.inl (rfl : H (f j) = H (f j)))
  have omitCell := (h.owns (f j) (D j)).mpr (.inr ⟨j,rfl,rfl⟩)
  have entry := (path.entry (f j)).sub
  rw [← h.entry (f j)] at entry
  cases block : B (f j) with
  | keep =>
    rw [block] at count
    exact (show (0:ℕ) ≠ 1 by decide) count |>.elim
  | pair P ap n t x =>
    rw [block] at host omitCell entry
    obtain ⟨a,ea⟩ := host
    obtain ⟨b,eb⟩ := omitCell
    have zero : a = 0 := Fin.ext ((x.enter.before a).mp (by rw [ea]; exact entry))
    subst a
    have ne : b ≠ 0 := by
      intro e
      subst b
      exact path.separate j (f j) (eb.symm.trans ea)
    have one : b = 1 := by omega
    subst b
    exact ⟨P,ap,ea,eb,x.order ap⟩

theorem Allocation.kept (h : Allocation H D E F f B) (i : Fin k) (unused : i ∉ range f) :
    ∃ r : Retained p (H i) (E i) (F i), B i = .keep (H i) (E i) (F i) r := by
  have count := h.count i
  rw [if_neg (show ¬ ∃ j, f j = i from unused)] at count
  have host := (h.owns i (H i)).mpr (.inl rfl)
  have enter := h.entry i
  have leave := h.exit i
  cases block : B i with
  | pair =>
    rw [block] at count
    exact (show (1:ℕ) ≠ 0 by decide) count |>.elim
  | keep X L R r =>
    rw [block] at host enter leave
    change X = H i at host
    change L = E i at enter
    change R = F i at leave
    subst X L R
    exact ⟨r,rfl⟩

theorem Allocation.partition (h : Allocation H D E F f B)
    (path : MarkedPath p A H D E F I O) (X : Finset Space) :
    X ∈ oldCells H D ↔ ∃! i, (B i).hasOld X := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := h.place hx
    exact ⟨i,hi,fun _ hj => h.unique path hj hi⟩
  · rintro ⟨_,hi,_⟩
    exact h.old hi

/-- Disjointness concerns the old cells, not their geometric
boundaries. Different pairs are allowed to touch on whole faces. -/
theorem Allocation.disjoint (h : Allocation H D E F f B)
    (path : MarkedPath p A H D E F I O) (inj : Function.Injective f)
    {i j : Fin m} (ne : i ≠ j) :
    Disjoint ({H (f i), D i} : Set (Finset Space)) {H (f j), D j} := by
  have owned (a : Fin m) (X : Finset Space) (mem : X ∈ ({H (f a), D a} : Set (Finset Space))) :
      (B (f a)).hasOld X := by
    apply (h.owns _ _).mpr
    rcases mem with e | e
    · exact .inl e
    · exact .inr ⟨a,rfl,e⟩
  exact Set.disjoint_left.mpr fun X hi hj =>
    ne (inj (h.unique path (owned i X hi) (owned j X hj)))

/-- Any fixed choice of free neighbors works, including the one
selected by the projected crossing tests on the original surface. -/
theorem MarkedPath.allocate_choice (path : MarkedPath p A H D E F I O)
    (mesh : ConeMesh p A (oldCells H D)) (free : ∀ j, FreePair p (H (f j)) (D j)) :
    Function.Injective f ∧ ∃ B : Fin k → Piece p, Allocation H D E F f B := by
  have prep (j : Fin m) := mesh.prepare (host_mem H D (f j)) (omission_mem H D j) (free j)
    (path.entry (f j)) (path.exit (f j)) (path.turn (f j)) (path.unused (f j) j)
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨S,s⟩ := (prep i).1
    obtain ⟨T,t⟩ := (prep j).1
    rw [← e] at t
    exact path.omissions (s.unique t (omission_mem H D j) (path.separate j (f i)))
  exact ⟨inj,path.allocate mesh inj (fun j => (prep j).2)⟩

#print axioms Allocation.changed
#print axioms Allocation.kept
#print axioms Allocation.disjoint
#print axioms MarkedPath.allocate_choice

end PolytopeGeometry.MarkedFlip
