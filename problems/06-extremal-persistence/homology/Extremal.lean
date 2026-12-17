import Orders
import Relabel

/-!
The source only specifies the first 56 nonempty snapshots up to graph
isomorphism. We allow a different permutation at each stage and arbitrary
remaining edge insertions. Every strict extension of the 56-edge graph has
a cone vertex.
-/

namespace FlagPersistence

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- The class represented by the Section 7 construction for twelve vertices.
There is no condition on the relative labellings of different snapshots. -/
def SectionSevenOrder (order : List Edge) : Prop :=
  Edgewise order ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 56 →
    Iso (graphOf (sectionSeven.take m)) (graphOf (order.take m))

theorem reference_mem : SectionSevenOrder sectionSeven :=
  ⟨orders_valid.1, fun _ _ _ => Iso.refl _⟩

/-- For each missing edge, one endpoint is already adjacent to every
vertex other than itself and the other endpoint. -/
def Ready (g : Graph) : Prop :=
  ∀ x y : Vertex, x ≠ y → ¬ Adj g x y →
    (∀ z, x ≠ z → y ≠ z → Adj g x z) ∨
    (∀ z, x ≠ z → y ≠ z → Adj g y z)

theorem ready_56 : Ready (graphOf (sectionSeven.take 56)) := by
  have mask : graphOf (sectionSeven.take 56) = 2722591445225226199227095355382988524542 := by
    decide +kernel
  rw [mask]
  unfold Ready
  decide +kernel

theorem Ready.transport {g h : Graph} (r : Ready g) (i : Iso g h) : Ready h := by
  obtain ⟨σ, e⟩ := i.symm
  intro x y xy miss
  have nx : ¬ Adj g (σ x) (σ y) := fun a => miss ((e x y).mpr a)
  rcases r _ _ (σ.injective.ne xy) nx with l | l
  · exact Or.inl fun z xz yz => (e _ _).mpr (l _ (σ.injective.ne xz) (σ.injective.ne yz))
  · exact Or.inr fun z xz yz => (e _ _).mpr (l _ (σ.injective.ne xz) (σ.injective.ne yz))

theorem Adj.enlarge {s t : List Edge} (st : s ⊆ t) {x y : Vertex}
    (a : Adj (graphOf s) x y) : Adj (graphOf t) x y := by
  simp only [Adj, has_graphOf] at a ⊢
  exact a.imp (fun h => ⟨h.1, st h.2⟩) (fun h => ⟨h.1, st h.2⟩)

theorem ready_extension {order : List Edge} (ho : SectionSevenOrder order)
    {m : ℕ} (hm : 56 < m) (hlen : m ≤ order.length) :
    ∃ a, ∀ b, a ≠ b → Adj (graphOf (order.take m)) a b := by
  have perm : order.Perm edges := ho.1
  have nd := perm.nodup_iff.mpr orders_valid.2.2.1
  have fresh : ∃ e ∈ order.take m, e ∉ order.take 56 := by
    by_contra! bad
    have sub : order.take m ⊆ order.take 56 := fun _ he => bad _ he
    have le := ((List.take_sublist m order).nodup nd).length_le_of_subset sub
    rw [List.length_take, List.length_take] at le
    omega
  obtain ⟨⟨x, y⟩, fresh, missing⟩ := fresh
  have xy := (mem_edges x y).mp (perm.mem_iff.mp (List.mem_of_mem_take fresh))
  have miss : ¬ Adj (graphOf (order.take 56)) x y := fun a =>
    missing ((has_graphOf _ _).mp (a.edge xy))
  have newEdge : Adj (graphOf (order.take m)) x y :=
    Or.inl ⟨xy, (has_graphOf _ _).mpr fresh⟩
  have r := ready_56.transport (ho.2 56 (by decide) le_rfl)
  have sub := List.take_subset_take_left order hm.le
  rcases r x y xy.ne miss with hx | hy
  · refine ⟨x, fun z xz => ?_⟩
    by_cases yz : y = z
    · exact yz ▸ newEdge
    · exact Adj.enlarge sub (hx z xz yz)
  · refine ⟨y, fun z yz => ?_⟩
    by_cases xz : x = z
    · exact xz ▸ newEdge.symm
    · exact Adj.enlarge sub (hy z xz yz)

variable (K : Type*) [Field K]

theorem trace_prefixes (order : List Edge) (g : Graph) :
    traceFrom K g order = (List.range order.length).map
      (fun i => betti K ((order.take (i + 1)).foldl insertEdge g)) := by
  induction order generalizing g with
  | nil => simp [traceFrom]
  | cons e es ih =>
    rw [traceFrom, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, ih]
    rfl

theorem final_zeros {order : List Edge} (ho : SectionSevenOrder order)
    {m : ℕ} (hm : 56 < m) (hlen : m ≤ order.length) :
    betti K (graphOf (order.take m)) = 0 := by
  obtain ⟨v, hv⟩ := ready_extension ho hm hlen
  exact cone_zero K v hv

/-- No alignment of the isomorphisms across different times is needed. -/
theorem same_trace {order : List Edge} (ho : SectionSevenOrder order) :
    traceFrom K 0 order = traceFrom K 0 sectionSeven := by
  have hlen := (show order.Perm edges from ho.1).length_eq.trans
    (show sectionSeven.Perm edges from reference_mem.1).length_eq.symm
  rw [trace_prefixes, trace_prefixes, hlen]
  apply List.map_congr_left
  intro i hi
  change betti K (graphOf (order.take (i + 1))) =
    betti K (graphOf (sectionSeven.take (i + 1)))
  by_cases early : i + 1 ≤ 56
  · exact (betti_iso K (ho.2 (i + 1) (by omega) early)).symm
  · have hl := List.mem_range.mp hi
    rw [final_zeros K ho (by omega) (by omega),
      final_zeros K reference_mem (by omega) (by omega)]

#print axioms same_trace

end FlagPersistence
