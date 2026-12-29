import MarkedFlipOpening

/-!
The cycle-to-traversal lemma using a closed list of triangles. A cycle
starts and ends at the opening F, with no repetitions in between.
Only ordinary side incidence, the prescribed turn and one free-side
test per omitted triangle are used. An omitted neighbor on the rim
is excluded by the supplied geometry, not by a combinatorial test.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip

variable {ι : Type} {Q : Finset Space} {p a b c : Space} {R : HullRows Q ι} {u : ι}
    {T : Finset (Finset Space)} {F X : Finset Space} {k : ℕ}

/-- The vertices of Q tight on row u are precisely the three sites of F. -/
structure Opening (R : HullRows Q ι) (u : ι) (F : Finset Space) : Prop where
  three : F.card = 3
  sites : F ⊆ Q
  facet : ∀ v ∈ Q, R.h u v = R.b u ↔ v ∈ F

/-- In a triangulated sphere a side has only two incident triangles.
The proof only needs the exclusion of a third distinct triangle. -/
def SideIncidence (T : Finset (Finset Space)) : Prop :=
  ∀ X ∈ T, ∀ Y ∈ T, ∀ Z ∈ T, X ≠ Y → Y ≠ Z → X ≠ Z →
    ∀ S : Finset Space, S.card = 2 → S ⊆ X → S ⊆ Y → S ⊆ Z → False

def cycleEdge (C : Fin (k+2) → Finset Space) (i : Fin (k+1)) :=
  C i.castSucc ∩ C i.succ

/-- Read the closed list as F, H₁, …, Hₖ, F. -/
structure DualCycle (T : Finset (Finset Space)) (F : Finset Space)
    (C : Fin (k+2) → Finset Space) : Prop where
  length : 2 ≤ k
  member : ∀ i, C i ∈ T
  start : C 0 = F
  finish : C (Fin.last (k+1)) = F
  simple : ∀ i j : Fin (k+2), i.val < j.val → j.val < i.val + (k+1) → C i ≠ C j
  adjacent : ∀ i, (cycleEdge C i).card = 2

variable {C : Fin (k+2) → Finset Space}

def visits (C : Fin (k+2) → Finset Space) (i : Fin k) : Finset Space :=
  C i.castSucc.succ

def omitted (T : Finset (Finset Space)) (C : Fin (k+2) → Finset Space) :=
  T.filter (fun X => X ∉ range C)

theorem DualCycle.visited (cycle : DualCycle T F C) (i : Fin k) :
    visits C i ∈ T.erase F := by
  refine Finset.mem_erase.mpr ⟨?_,cycle.member _⟩
  rw [← cycle.start]
  exact (cycle.simple 0 i.castSucc.succ (by simp) (by simp)).symm

theorem DualCycle.split (cycle : DualCycle T F C) (X : Finset Space) :
    X ∈ range C ↔ X = F ∨ X ∈ range (visits C) := by
  constructor
  · rintro ⟨j,rfl⟩
    by_cases zero : j.val = 0
    · rw [show j = 0 from Fin.ext zero,cycle.start]
      exact .inl rfl
    by_cases last : j.val = k + 1
    · rw [show j = Fin.last (k+1) from Fin.ext last,cycle.finish]
      exact .inl rfl
    let i : Fin k := ⟨j.val - 1, by omega⟩
    have e : i.castSucc.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    exact .inr ⟨i,congrArg C e⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨0,cycle.start⟩
    · exact ⟨i.castSucc.succ,rfl⟩

theorem DualCycle.injective (cycle : DualCycle T F C) : Function.Injective (visits C) := by
  intro i j eq
  rcases lt_trichotomy i.val j.val with lt | e | gt
  · exact (cycle.simple i.castSucc.succ j.castSucc.succ (by simpa)
      (by change j.val + 1 < i.val + 1 + (k+1); omega) eq).elim
  · exact Fin.ext e
  · exact (cycle.simple j.castSucc.succ i.castSucc.succ (by simpa)
      (by change i.val + 1 < j.val + 1 + (k+1); omega) eq.symm).elim

theorem DualCycle.turns (cycle : DualCycle T F C) (inc : SideIncidence T) (i : Fin k) :
    ((cycleEdge C i.castSucc).card = 2 ∧ cycleEdge C i.castSucc ⊆ visits C i) ∧
    ((cycleEdge C i.succ).card = 2 ∧ cycleEdge C i.succ ⊆ visits C i) ∧
    cycleEdge C i.castSucc ≠ cycleEdge C i.succ := by
  refine ⟨⟨cycle.adjacent _,Finset.inter_subset_right⟩,
    ⟨cycle.adjacent _,Finset.inter_subset_left⟩,?_⟩
  intro same
  have len := cycle.length
  have last : cycleEdge C i.castSucc ⊆ C i.succ.succ := by
    rw [same]
    exact Finset.inter_subset_right
  exact inc _ (cycle.member i.castSucc.castSucc) _ (cycle.member i.castSucc.succ)
    _ (cycle.member i.succ.succ)
    (cycle.simple _ _ (by change i.val < i.val+1; omega)
      (by change i.val+1 < i.val+(k+1); omega))
    (cycle.simple _ _ (by change i.val+1 < i.val+1+1; omega)
      (by change i.val+1+1 < i.val+1+(k+1); omega))
    (cycle.simple _ _ (by change i.val < i.val+1+1; omega)
      (by change i.val+1+1 < i.val+(k+1); omega))
    _ (cycle.adjacent i.castSucc) Finset.inter_subset_left Finset.inter_subset_right last

/-- Crossings with F are impossible. Projecting a point of the other
triangle strictly below F puts it strictly inside its own support.
Thus the open segment of projected opposite vertices cannot meet
the common edge on that plane. -/
theorem Opening.no_cross (op : Opening R u F) (s : Stacked p R u)
    (base : SurfaceAway R u (T.erase F : Finset (Finset Space))) (hx : X ∈ T.erase F) :
    ¬ CrossIn (Stacked.project p R u) F X := by
  rintro ⟨v,w,y,z,eF,eX,h⟩
  have ne := (Finset.mem_erase.mp hx).1
  have front (x : Space) (mem : x ∈ F) : Stacked.project p R u x = x := by
    have tight := (op.facet x (op.sites mem)).mpr mem
    rw [Stacked.project,tight,show R.h u p - R.b u = Stacked.gap p R u from rfl,
      div_self s.gap_pos.ne',rayPoint,one_smul,add_sub_cancel]
  have vf : v ∈ F := by rw [eF]; simp
  have wf : w ∈ F := by rw [eF]; simp
  have yf : y ∈ F := by rw [eF]; simp
  have zx : z ∈ X := by rw [eX]; simp
  have zn : z ∉ F := by
    intro hz
    have sub : X ⊆ F := by rw [eX]; simp [Finset.insert_subset_iff,vf,wf,hz]
    exact ne (Finset.eq_of_subset_of_card_le sub (by rw [op.three,(base.triangles X hx).1]))
  have zQ := (base.triangles X hx).2 zx
  have zbelow : R.h u z < R.b u := lt_of_le_of_ne
    ((R.describes z).mp (subset_convexHull ℝ _ zQ) u) (fun eq => zn ((op.facet z zQ).mp eq))
  obtain ⟨i,off,tight,_⟩ := base.support X hx
  have vtop := tight v (by rw [eX]; simp)
  have wtop := tight w (by rw [eX]; simp)
  have ztop := tight z zx
  have ybound := (R.describes y).mp (subset_convexHull ℝ _ (op.sites yf)) i
  have zstrict : R.h i (Stacked.project p R u z) < R.b i := by
    have small := (div_lt_one (sub_pos.mpr (zbelow.trans s.beyond))).mpr
      (show Stacked.gap p R u < R.h u p - R.h u z from sub_lt_sub_left zbelow _)
    rw [Stacked.project,rayPoint,map_add,map_smul,map_sub,smul_eq_mul,ztop]
    have hmul := mul_lt_mul_of_pos_right small (sub_pos.mpr (s.below i off))
    linarith only [hmul]
  rw [front v vf,front w wf,front y yf] at h
  obtain ⟨x,⟨α,β,_,_,one,eq⟩,γ,δ,hy,hz,total,other⟩ := h
  have e := congrArg (R.h i) (eq.trans other.symm)
  simp only [map_add,map_smul,smul_eq_mul,vtop,wtop] at e
  have strict := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ybound hy.le)
    (mul_lt_mul_of_pos_left zstrict hz)
  rw [← add_mul,total,one_mul,← e,← add_mul,one,one_mul] at strict
  exact lt_irrefl _ strict

def enumerateOmissions (T : Finset (Finset Space)) (C : Fin (k+2) → Finset Space)
    (j : Fin (omitted T C).card) : Finset Space :=
  ((omitted T C).equivFin.symm j).val

theorem DualCycle.partition (cycle : DualCycle T F C) :
    oldCells (visits C) (enumerateOmissions T C) = (↑(T.erase F) : Set (Finset Space)) := by
  ext X
  constructor
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact cycle.visited i
    · have h := Finset.mem_filter.mp ((omitted T C).equivFin.symm j).property
      exact Finset.mem_erase.mpr ⟨fun e => h.2 ((cycle.split _).mpr (.inl e)),h.1⟩
  · intro hx
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hx
    by_cases hit : X ∈ range C
    · exact Or.inl (((cycle.split X).mp hit).resolve_left ne)
    · let y : omitted T C := ⟨X,Finset.mem_filter.mpr ⟨inside,hit⟩⟩
      exact Or.inr ⟨(omitted T C).equivFin y,congrArg Subtype.val
        ((omitted T C).equivFin.symm_apply_apply y)⟩

/-- Lemma 6.1, for a simple dual cycle supplied as a closed list.
The marked edges and the omission count are computed from the list.
Every omitted triangle needs some visited free neighbor. No choice
of a disjoint matching, oriented order or 3D replacement is required. -/
theorem cycle_to_traversal [Fintype ι] (s : Stacked p R u)
    (full : affineSpan ℝ (Q : Set Space) = ⊤) (op : Opening R u {a,b,c})
    (base : SurfaceAway R u (↑(T.erase {a,b,c}) : Set (Finset Space)))
    (inc : SideIncidence T) (cycle : DualCycle T {a,b,c} C)
    (first : cycleEdge C 0 = {a,c}) (last : cycleEdge C (Fin.last k) = {b,c})
    (free : ∀ X ∈ T, X ∉ range C → ∃ Y ∈ range C, CrossIn (Stacked.project p R u) Y X) :
    ∃ (n : ℕ) (t : Fin n → Finset Space), HamiltonianMesh (insert p Q) t ∧
      k + (omitted T C).card ≤ n ∧ n ≤ k + (omitted T C).card + (omitted T C).card ∧
      (∀ j, j.val = 0 → ({p,a,c} : Finset Space) ⊆ t j) ∧
      (∀ j, j.val + 1 = n → ({p,b,c} : Finset Space) ⊆ t j) := by
  have height (v : Space) (h : v ∈ ({a,b,c} : Finset Space)) : R.h u v = R.b u :=
    (op.facet v (op.sites h)).mpr h
  have old : SurfaceAway R u (oldCells (visits C) (enumerateOmissions T C)) := by
    rw [cycle.partition]
    exact base
  have hit (j : Fin (omitted T C).card) : enumerateOmissions T C j ∈ T ∧
      enumerateOmissions T C j ∉ range C :=
    Finset.mem_filter.mp ((omitted T C).equivFin.symm j).property
  have inj : Function.Injective (enumerateOmissions T C) := by
    intro i j h
    exact (omitted T C).equivFin.symm.injective (Subtype.ext h)
  have separate (j i) : enumerateOmissions T C j ≠ visits C i :=
    fun e => (hit j).2 ((cycle.split _).mpr (.inr ⟨i,e.symm⟩))
  have len := cycle.length
  refine stacked_marked_case a b c s full old (height _ (by simp)) (height _ (by simp))
    (height _ (by simp)) (by omega) cycle.injective inj separate (cycleEdge C)
    (cycle.turns inc) first last ?_
  intro j
  obtain ⟨Y,hy,cross⟩ := free _ (hit j).1 (hit j).2
  rcases (cycle.split Y).mp hy with e | ⟨i,rfl⟩
  · subst Y
    have outside : enumerateOmissions T C j ∈ T.erase {a,b,c} :=
      Finset.mem_erase.mpr ⟨fun h => (hit j).2 ((cycle.split _).mpr (.inl h)),(hit j).1⟩
    exact (op.no_cross s base outside cross).elim
  · exact ⟨i,cross⟩

#print axioms Opening.no_cross
#print axioms DualCycle.partition
#print axioms cycle_to_traversal

end PolytopeGeometry.MarkedFlip
