import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring
import Std

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/LinePortColors.lean` in a project with the
pinned mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.LinePortColors

abbrev Point (F : Type) := F × F

def det {F : Type} [CommRing F] (p q : Point F) : F :=
  p.1 * q.2 - p.2 * q.1

/-- Each pair of side vectors of a noncollinear triangle is nonparallel. -/
theorem triangle_sides_nonparallel {F : Type} [CommRing F] (a b c : Point F)
    (h : det (b - a) (c - a) ≠ 0) :
    det (b - a) (c - b) ≠ 0 ∧
    det (c - b) (a - c) ≠ 0 ∧
    det (a - c) (b - a) ≠ 0 := by
  have h₁ : det (b - a) (c - b) = det (b - a) (c - a) := by
    simp [det]
    ring
  have h₂ : det (c - b) (a - c) = det (b - a) (c - a) := by
    simp [det]
    ring
  have h₃ : det (a - c) (b - a) = det (b - a) (c - a) := by
    simp [det]
    ring
  rw [h₁, h₂, h₃]
  exact ⟨h, h, h⟩

/-- The four slopes are labeled by the two-bit vectors in F₂². -/
abbrev Color := BitVec 2

def portSum (a b : Color) : Color := a ^^^ b

/-- Sum the two incident side labels at each triangle vertex. The three
port labels are precisely the three different nonzero vectors. -/
theorem triangle_port_sums :
    ∀ a b c : Color, a ≠ b → b ≠ c → c ≠ a →
      portSum a b ≠ 0 ∧ portSum b c ≠ 0 ∧ portSum c a ≠ 0 ∧
      portSum a b ≠ portSum b c ∧ portSum b c ≠ portSum c a ∧
      portSum c a ≠ portSum a b := by decide +kernel

def intersectionSize (a b c d : Color) : Nat :=
  (if a = c ∨ a = d then 1 else 0) + (if b = c ∨ b = d then 1 else 0)

/-- For two unordered two-element slope sets, the port sums differ exactly
when the sets have one slope in common. -/
theorem differing_sums_iff_one_common :
    ∀ a b c d : Color, a ≠ b → c ≠ d →
      (portSum a b ≠ portSum c d ↔ intersectionSize a b c d = 1) := by
  decide +kernel

theorem port_sum_ne_zero :
    ∀ a b : Color, a ≠ b → portSum a b ≠ 0 := by decide +kernel

theorem triangle_port_parity :
    ∀ a b c : Color, portSum (portSum a b) (portSum (portSum b c) (portSum c a)) = 0 := by
  decide +kernel

/-- Three nonzero boundary labels have zero sum exactly when all are distinct. -/
theorem three_boundary_labels :
    ∀ a b c : Color, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (portSum a (portSum b c) = 0 ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a) := by decide +kernel

namespace Petersen

abbrev Vertex := Fin 10
abbrev Edge := Vertex × Vertex
abbrev EdgeColor := Fin 3

/-- Outer pentagon, five spokes, inner pentagram, ordered for pruning. -/
def edges : List Edge :=
  [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4),
   (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]

def shares (e f : Edge) : Bool :=
  e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2

def Proper (hostEdges : List Edge) (color : Edge → EdgeColor) : Prop :=
  ∀ e ∈ hostEdges, ∀ f ∈ hostEdges, e ≠ f → shares e f = true → color e ≠ color f

def available : List EdgeColor := [0, 1, 2]

def compatible (e : Edge) (c : EdgeColor) (placed : List (Edge × EdgeColor)) : Bool :=
  placed.all fun (f, d) => !(shares e f) || c != d

def search : List Edge → List (Edge × EdgeColor) → Bool
  | [], _ => true
  | e :: es, placed =>
    available.any fun c => compatible e c placed && search es ((e, c) :: placed)

private theorem available_covers : ∀ c : EdgeColor, c ∈ available := by decide +kernel

/-- Every proper coloring extending the placed colors survives the search. -/
theorem search_complete (hostEdges todo : List Edge) (placed : List (Edge × EdgeColor))
    (color : Edge → EdgeColor) (hProper : Proper hostEdges color)
    (hNodup : (todo ++ placed.map Prod.fst).Nodup)
    (hSubset : ∀ e ∈ todo ++ placed.map Prod.fst, e ∈ hostEdges)
    (hPlaced : ∀ p ∈ placed, p.2 = color p.1) :
    search todo placed = true := by
  induction todo generalizing placed with
  | nil => rfl
  | cons e es ih =>
    have hPerm : (e :: es ++ placed.map Prod.fst).Perm (es ++ e :: placed.map Prod.fst) :=
      List.perm_middle.symm
    have hCompatible : compatible e (color e) placed = true := by
      apply List.all_eq_true.mpr
      rintro ⟨f, d⟩ hfd
      have hf : f ∈ placed.map Prod.fst := List.mem_map.mpr ⟨(f, d), hfd, rfl⟩
      have hef : e ≠ f := by
        intro h
        subst f
        exact (List.nodup_cons.mp hNodup).1 (List.mem_append.mpr (Or.inr hf))
      have hcu := hPlaced (f, d) hfd
      change d = color f at hcu
      by_cases hs : shares e f = true
      · simp only [hs, Bool.not_true, Bool.false_or, bne_iff_ne, hcu]
        exact hProper e (hSubset e (by simp)) f (hSubset f (by simp [hf])) hef hs
      · simp [Bool.eq_false_iff.mpr hs]
    have hRest := ih ((e, color e) :: placed) (hPerm.nodup hNodup)
      (fun f hf => hSubset f (hPerm.mem_iff.mpr hf))
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hPlaced p hp)
    rw [search, List.any_eq_true]
    exact ⟨color e, available_covers _, by simp [hCompatible, hRest]⟩

private theorem edges_nodup : edges.Nodup := by decide +kernel

theorem search_exhausted : search edges [] = false := by decide +kernel

/-- The Petersen graph has no proper three-edge-coloring. -/
theorem no_three_edge_coloring (color : Edge → EdgeColor) : ¬Proper edges color := by
  intro hp
  have h := search_complete edges edges [] color hp (by simpa using edges_nodup)
    (by simp) (by simp)
  rw [search_exhausted] at h
  contradiction

def incident (v : Vertex) (e : Edge) : Prop :=
  v = e.1 ∨ v = e.2

private theorem common_vertex (e f : Edge) (h : shares e f = true) :
    ∃ v, incident v e ∧ incident v f := by
  simp only [shares, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact ⟨e.1, Or.inl rfl, Or.inl h⟩
  · exact ⟨e.1, Or.inl rfl, Or.inr h⟩
  · exact ⟨e.2, Or.inr rfl, Or.inl h⟩
  · exact ⟨e.2, Or.inr rfl, Or.inr h⟩

private def encodeNonzero (a : Color) : EdgeColor :=
  if a = 1 then 0 else if a = 2 then 1 else 2

private theorem encode_inj_on_nonzero :
    ∀ a b : Color, a ≠ 0 → b ≠ 0 → encodeNonzero a = encodeNonzero b → a = b := by
  decide +kernel

def label (pair : Color × Color) : Color := portSum pair.1 pair.2

def commonSize (a b : Color × Color) : Nat := intersectionSize a.1 a.2 b.1 b.2

/-- An incidence assignment on Petersen with distinct slope pairs and
locally distinct port labels must have an edge whose two pairs share
exactly one slope. Otherwise the common labels three-edge-color Petersen. -/
theorem some_single_overlap (ports : Vertex → Edge → Color × Color)
    (hPairs : ∀ e ∈ edges, ∀ v, incident v e → (ports v e).1 ≠ (ports v e).2)
    (hLocal : ∀ v e f, e ∈ edges → f ∈ edges → e ≠ f → incident v e → incident v f →
      label (ports v e) ≠ label (ports v f)) :
    ∃ e ∈ edges, commonSize (ports e.1 e) (ports e.2 e) = 1 := by
  by_contra hNo
  have agree (e : Edge) (he : e ∈ edges) : label (ports e.1 e) = label (ports e.2 e) := by
    by_contra hDiff
    apply hNo
    refine ⟨e, he, ?_⟩
    exact (differing_sums_iff_one_common _ _ _ _
      (hPairs e he e.1 (Or.inl rfl)) (hPairs e he e.2 (Or.inr rfl))).mp hDiff
  have leftLabel (e : Edge) (he : e ∈ edges) (v : Vertex) (hv : incident v e) :
      label (ports v e) = label (ports e.1 e) := by
    rcases hv with h | h
    · rw [h]
    · rw [h, agree e he]
  let color := fun e : Edge => encodeNonzero (label (ports e.1 e))
  apply no_three_edge_coloring color
  intro e he f hf hef hshare hcolor
  obtain ⟨v, hve, hvf⟩ := common_vertex e f hshare
  have hzero (e : Edge) (he : e ∈ edges) : label (ports e.1 e) ≠ 0 :=
    port_sum_ne_zero _ _ (hPairs e he e.1 (Or.inl rfl))
  have heq := encode_inj_on_nonzero _ _ (hzero e he) (hzero f hf) hcolor
  exact hLocal v e f he hf hef hve hvf
    ((leftLabel e he v hve).trans (heq.trans (leftLabel f hf v hvf).symm))

end Petersen

end DegreeFourSlopes.LinePortColors

#print axioms DegreeFourSlopes.LinePortColors.triangle_sides_nonparallel
#print axioms DegreeFourSlopes.LinePortColors.triangle_port_sums
#print axioms DegreeFourSlopes.LinePortColors.differing_sums_iff_one_common
#print axioms DegreeFourSlopes.LinePortColors.Petersen.no_three_edge_coloring

#print axioms DegreeFourSlopes.LinePortColors.triangle_port_parity
#print axioms DegreeFourSlopes.LinePortColors.three_boundary_labels
#print axioms DegreeFourSlopes.LinePortColors.Petersen.some_single_overlap
