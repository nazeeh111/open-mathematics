import Std

namespace DecisionTreeLearning.ConflictHints

/-- A leaf identity determines its conflict coordinates relative to the fixed anchor. -/
abbrev Mask := Nat → Prop

def Hits (candidate mask : Mask) : Prop := ∃ i, candidate i ∧ mask i

/-- A witnessed mask missed by the current candidate cannot belong to any
previously witnessed leaf whose mask the candidate hits. -/
theorem witness_fresh {Leaf : Type} (mask : Leaf → Mask) (candidate : Mask)
    (seen : List Leaf) (newLeaf : Leaf)
    (covers : ∀ l ∈ seen, Hits candidate (mask l))
    (misses : ∀ i, candidate i → ¬mask newLeaf i) : newLeaf ∉ seen := by
  intro old
  obtain ⟨i, chosen, lies⟩ := covers newLeaf old
  exact misses i chosen lies

/-- Each cons adds a witnessed leaf; the list is in reverse time order.
The candidate may be chosen adaptively and arbitrarily at each round. -/
inductive Trace {Leaf : Type} (mask : Leaf → Mask) : List Leaf → Prop where
  | start : Trace mask []
  | step {past : List Leaf} (hist : Trace mask past) (next : Leaf) (candidate : Mask)
      (covers : ∀ l ∈ past, Hits candidate (mask l))
      (misses : ∀ i, candidate i → ¬mask next i) : Trace mask (next :: past)

theorem trace_nodup {Leaf : Type} (mask : Leaf → Mask) {trace : List Leaf}
    (run : Trace mask trace) : trace.Nodup := by
  induction run with
  | start => exact List.nodup_nil
  | step hist next candidate covers misses ih =>
    exact List.nodup_cons.mpr ⟨witness_fresh _ _ _ _ covers misses, ih⟩

/-- A finite inventory containing all leaf identities bounds the number of
successful witness insertions in every such adaptive run. -/
theorem iteration_bound {Leaf : Type} [DecidableEq Leaf] (mask : Leaf → Mask)
    {trace : List Leaf} (run : Trace mask trace) (inventory : List Leaf)
    (available : ∀ l ∈ trace, l ∈ inventory) : trace.length ≤ inventory.length := by
  have distinct := trace_nodup mask run
  clear run
  induction trace generalizing inventory with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
    have mem : a ∈ inventory := available a (by simp)
    have inRest : ∀ l ∈ rest, l ∈ inventory.erase a := by
      intro l hl
      have ne : l ≠ a := fun eq => fresh (eq ▸ hl)
      exact (List.mem_erase_of_ne ne).mpr (available l (by simp [hl]))
    have bound := ih (inventory.erase a) inRest restDistinct
    have positive : 0 < inventory.length := by
      cases inventory with
      | nil => simp at mem
      | cons => simp
    rw [List.length_erase_of_mem mem] at bound
    simp only [List.length_cons]
    omega

#print axioms witness_fresh
#print axioms trace_nodup
#print axioms iteration_bound

end DecisionTreeLearning.ConflictHints
