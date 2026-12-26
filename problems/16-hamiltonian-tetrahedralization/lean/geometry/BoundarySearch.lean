import SurfaceCone

/-!
Decision trees for rechoosing the apex. The two-dimensional input
consists of a triangulated surface, its supporting planes and the
internal diagonals of the facets. No depth bound is built into Plan.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.BoundarySearch
set_option maxHeartbeats 900000

abbrev Triangle := Finset Space
abbrev Edge := Finset Space
abbrev Faces := Finset Triangle
abbrev Edges := Finset Edge

variable {A : Finset Space} {F : Faces} {K J D : Edges} {p : Space}
  {f g : Triangle} {e : Edge}

def Across (F : Faces) (e : Edge) (f g : Triangle) : Prop :=
  f ∈ F ∧ g ∈ F ∧ e.card = 2 ∧ e ⊆ f ∧ e ⊆ g

inductive Closed (F : Faces) (K : Edges) (p : Space) : Triangle → Prop
  | start {f} : f ∈ F → p ∈ f → Closed F K p f
  | step {f g e} : Closed F K p f → e ∈ K → Across F e f g → Closed F K p g

theorem closed_mem (h : Closed F K p f) : f ∈ F := by
  cases h with
  | start hf _ => exact hf
  | step _ _ h => exact h.2.1

theorem closed_mono (sub : K ⊆ D) (h : Closed F K p f) : Closed F D p f := by
  induction h with
  | start hf hp => exact .start hf hp
  | step _ he h ih => exact .step ih (sub he) h

def Frontier (F : Faces) (K : Edges) (p : Space) (e : Edge) : Prop :=
  ∃ f g, Closed F K p f ∧ Across F e f g ∧ ¬Closed F K p g

theorem closed_eq (sub : K ⊆ D)
    (stable : ∀ e ∈ D, ¬Frontier F K p e) :
    Closed F D p = Closed F K p := by
  funext g
  apply propext
  refine ⟨?_, closed_mono sub⟩
  intro hg
  induction hg with
  | start hf hp => exact .start hf hp
  | step _ he h ih =>
    exact Classical.byContradiction fun no => stable _ he ⟨_, _, ih, h, no⟩

/-- A full order of exactly the triangles outside the current closure. -/
def Route (F : Faces) (K : Edges) (p : Space) : Prop :=
  ∃ (n : ℕ) (t : Fin n → Triangle), 0 < n ∧ Function.Injective t ∧
    (∀ f, (∃ i, t i = f) ↔ f ∈ F ∧ ¬Closed F K p f) ∧
    ∀ i j, i.val + 1 = j.val → (t i ∩ t j).card = 2

theorem route_of_stable (sub : K ⊆ D)
    (stable : ∀ e ∈ D, ¬Frontier F K p e) (path : Route F K p) :
    Route F D p := by
  unfold Route
  rw [closed_eq sub stable]
  exact path

/-- For the application the budget at a vertex is its degree minus four.
Protected edges include every side opposite the initial fan apex. -/
structure Budget where
  protectedEdges : Edges
  incident : Space → Edges
  cap : Space → ℕ

def Legal (B : Budget) (D : Edges) : Prop :=
  (∀ e ∈ D, e ∉ B.protectedEdges) ∧
  ∀ x, (D ∩ B.incident x).card ≤ B.cap x

variable {B : Budget}

theorem legal_mono (ok : Legal B D) (sub : K ⊆ D) : Legal B K := by
  refine ⟨fun e he => ok.1 e (sub he), fun x => le_trans (Finset.card_le_card ?_) (ok.2 x)⟩
  intro a ha
  exact Finset.mem_inter.mpr ⟨sub (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩

def Avoid (D J : Edges) : Prop := ∀ e ∈ J, e ∉ D

theorem first (L : List Edge) (hit : ∃ e ∈ L, e ∈ D) :
    ∃ (l : List Edge) (e : Edge) (r : List Edge),
      L = l ++ e :: r ∧ e ∈ D ∧ (∀ x ∈ l, x ∉ D) := by
  induction L with
  | nil => simp at hit
  | cons a L ih =>
    by_cases h : a ∈ D
    · exact ⟨[], a, L, rfl, h, by simp⟩
    obtain ⟨b, hb, hd⟩ := hit
    have step : b ∈ L := (List.mem_cons.mp hb).resolve_left (fun eq => h (eq ▸ hd))
    obtain ⟨l, e, r, eq, he, none⟩ := ih ⟨b, step, hd⟩
    refine ⟨a :: l, e, r, by rw [eq]; rfl, he, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact h
    · exact none x old

/-- K records deletions already made, J edges known to survive.
A node need only branch at the boundary of its own closed set. -/
inductive Plan (A : Finset Space) (B : Budget) (F : Faces) : Edges → Edges → Prop
  | node {K J : Edges} {v : Space} (member : v ∈ A) (order : Route F K v)
      (tests : List Edge)
      (covers : ∀ e, e ∉ K → e ∉ J → Legal B (insert e K) →
        Frontier F K v e → e ∈ tests)
      (children : ∀ (l : List Edge) (e : Edge) (r : List Edge),
        tests = l ++ e :: r → Plan A B F (insert e K) (J ∪ l.toFinset)) :
      Plan A B F K J

theorem choose_apex (tree : Plan A B F K J) (ok : Legal B D)
    (sub : K ⊆ D) (kept : Avoid D J) : ∃ v ∈ A, Route F D v := by
  induction tree with
  | @node K J v member order tests covers _ ih =>
    by_cases hit : ∃ e ∈ tests, e ∈ D
    · obtain ⟨l, e, r, eq, he, no⟩ := first tests hit
      apply ih l e r eq (Finset.insert_subset_iff.mpr ⟨he, sub⟩)
      intro x hx
      rcases Finset.mem_union.mp hx with old | more
      · exact kept x old
      · exact no x (List.mem_toFinset.mp more)
    · refine ⟨v, member, route_of_stable sub ?_ order⟩
      intro e he crosses
      have fresh : e ∉ K := by
        obtain ⟨f, g, hf, fg, hg⟩ := crosses
        exact fun known => hg (.step hf known fg)
      have legal := legal_mono ok (Finset.insert_subset_iff.mpr ⟨he, sub⟩)
      exact hit ⟨e, covers e fresh (fun hj => kept e hj he) legal crosses, he⟩

variable {I : Type} {R : HullRows A I}

/-- The input before a cone vertex or an order is chosen. The row
indexed by owner f is the supporting plane of the polygon containing f. -/
structure Boundary (R : HullRows A I) (F : Faces) where
  owner : Triangle → I
  triangles : ∀ f ∈ F, f.card = 3 ∧ f ⊆ A
  supports : ∀ f ∈ F, (∀ x ∈ f, R.h (owner f) x = R.b (owner f)) ∧
    {x | R.h (owner f) x = R.b (owner f)} ⊆ (affineSpan ℝ (f : Set Space) : Set Space)
  covers : ∀ i, ∀ x ∈ convexHull ℝ (A : Set Space), R.h i x = R.b i →
    ∃ f ∈ F, owner f = i ∧ x ∈ convexHull ℝ (f : Set Space)
  meets : ∀ f ∈ F, ∀ g ∈ F, convexHull ℝ (f : Set Space) ∩ convexHull ℝ (g : Set Space) =
    convexHull ℝ ((f : Set Space) ∩ (g : Set Space))

/-- Deleted edges are internal to a single facet. Within each facet
they connect all its triangles. -/
structure Diagonals (S : Boundary R F) (D : Edges) : Prop where
  same : ∀ {f g e}, e ∈ D → Across F e f g → S.owner f = S.owner g
  connected : ∀ f ∈ F, ∀ g ∈ F, S.owner f = S.owner g →
    Relation.ReflTransGen (fun u v => ∃ e ∈ D, Across F e u v) f g

variable {S : Boundary R F}

theorem closed_tight (diag : Diagonals S D) (h : Closed F D p f) :
    R.h (S.owner f) p = R.b (S.owner f) := by
  induction h with
  | start hf hp => exact (S.supports _ hf).1 p hp
  | step _ he adj ih =>
    rw [← diag.same he adj]
    exact ih

theorem tight_closed (hA : IsVertexSet A) (diag : Diagonals S D)
    (hp : p ∈ A) (hf : f ∈ F) (tight : R.h (S.owner f) p = R.b (S.owner f)) :
    Closed F D p f := by
  obtain ⟨g, hg, same, hits⟩ := S.covers _ p (subset_convexHull ℝ _ hp) tight
  have mem : p ∈ g := by
    by_contra no
    apply hA.2 p hp
    apply convexHull_mono _ hits
    intro x hx
    refine ⟨(S.triangles g hg).2 hx, ?_⟩
    intro eq
    exact no ((Set.mem_singleton_iff.mp eq) ▸ hx)
  have walk := diag.connected g hg f hf same
  clear same tight hf
  induction walk with
  | refl => exact .start hg mem
  | tail _ step ih =>
    obtain ⟨e, he, fg⟩ := step
    exact .step ih he fg

/-- Rechoose a cone vertex on the actual polygonal surface and recover
a volume mesh and its Hamiltonian path. The input paths in the decision
tree are combinatorial orders of triangles in the triangulated boundary. -/
theorem mesh_of_plan [Fintype I] (hA : IsVertexSet A) (diag : Diagonals S D)
    (ok : Legal B D) (plan : Plan A B F ∅ ∅) :
    ∃ (n : ℕ) (cells : Fin n → Finset Space), HamiltonianMesh A cells := by
  obtain ⟨v, hv, n, t, positive, inj, order, adj⟩ :=
    choose_apex plan ok (Finset.empty_subset _) (by intro e he; simp at he)
  have entry (i : Fin n) := (order (t i)).mp ⟨i, rfl⟩
  refine ⟨n, fun i => insert v (t i), cone_supported_path R
    ⟨positive, inj, hv, fun i => S.triangles _ (entry i).1, ?_, ?_, ?_, adj⟩⟩
  · intro i
    refine ⟨S.owner (t i), ?_, S.supports _ (entry i).1⟩
    exact lt_of_le_of_ne ((R.describes v).mp (subset_convexHull ℝ _ hv) _)
      (fun eq => (entry i).2 (tight_closed hA diag hv (entry i).1 eq))
  · intro a strict x hx eq
    obtain ⟨f, hf, own, inside⟩ := S.covers a x hx eq
    have out : ¬Closed F D v f := by
      intro closed
      apply strict.ne
      rw [← own]
      exact closed_tight diag closed
    obtain ⟨j, rfl⟩ := (order f).mpr ⟨hf, out⟩
    exact ⟨j, inside⟩
  · exact fun i j => S.meets _ (entry i).1 _ (entry j).1

#print axioms closed_tight
#print axioms tight_closed
#print axioms mesh_of_plan
#print axioms closed_mem
#print axioms closed_mono
#print axioms closed_eq
#print axioms route_of_stable
#print axioms legal_mono
#print axioms first
#print axioms choose_apex
end PolytopeGeometry.BoundarySearch
