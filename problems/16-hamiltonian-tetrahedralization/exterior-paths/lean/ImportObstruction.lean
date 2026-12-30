import EightPackingTests
import EightCrossing

/-!
An external consumer. Both refutations are stated here directly on a
candidate list and a proposed vertex ordering. The third applies to the
uncontracted exterior groups, including arbitrary path-shaped groups.
-/

open EightPoints ExteriorPath

theorem by_incidence (T : List Tet) (ordered : ∀ t ∈ T, Sorted t)
    (boundary : ∀ f ∈ faces, total (incidence f) T = required f)
    (xs : List (Node Tet Mark)) (uses_all : xs.Perm (allNodes T marks))
    (once : xs.Nodup) (path : Walk adjacency xs) : False :=
  no_path ⟨ordered,boundary⟩ ⟨xs,uses_all,once,path⟩

theorem by_packing (T : List Tet) (ordered : ∀ t ∈ T, Sorted t)
    (apart : T.Pairwise (fun s t => ∀ q : Packing.Sample,
      (∃ a, Packing.Barycentric q s a) → ¬ (∃ b, Packing.Barycentric q t b)))
    (xs : List (Node Tet Mark)) (uses_all : xs.Perm (allNodes T marks))
    (once : xs.Nodup) (path : Walk adjacency xs) : False :=
  Packing.no_path ordered apart ⟨xs,uses_all,once,path⟩

theorem uncontracted {β : Type} (T : List Tet) (ordered : ∀ t ∈ T, Sorted t)
    (apart : Packing.Disjoint T) (tag : β → Mark) (external : List β)
    (all : ∀ m, (∃ x ∈ external, tag x = m) ↔ m ∈ marks)
    (edge : Node Tet β → Node Tet β → Prop)
    (contacts : ∀ x y, edge x y → grouped touches (forget tag x) (forget tag y)) :
    ¬ Hamilton edge (allNodes T external) :=
  Packing.no_path_expanded ordered apart all contacts

example : ¬ Hamilton adjacency (allNodes Tests.witness marks) :=
  Packing.no_path Tests.sorted Tests.packing

example (m : Mark) (h : m ∈ marks) :
    Hamilton adjacency (allNodes Tests.witness (marks.erase m)) :=
  Tests.each_deletion m h

example (m n : Mark) (hm : m ∈ marks) (hn : n ∈ marks) (different : m ≠ n) :
    Hamilton (Tests.join m n) (allNodes Tests.witness marks) :=
  Tests.each_crossing m n hm hn different

#check general_position
#check supports
#check nondegenerate
#check marked_iff
#check incident
#check sharp_identity
#check no_path_clique
#check no_path
#check regular_no_path
#check no_path_expanded
#check Packing.no_path_clique
#check Packing.no_path
#check Packing.no_path_expanded
#check Tests.sharp
#check Tests.each_crossing
#print axioms by_incidence
#print axioms by_packing
#print axioms uncontracted
#print axioms EightPoints.Packing.no_path
#print axioms EightPoints.Tests.sharp
