import Std

namespace SectionCount

/-- Each chamber after the root has three old vertices on its attachment face. -/
theorem chamber_incidence_count (root : Nat) (newVertices : List Nat) :
    root + (newVertices.map (fun n => n + 3)).sum =
      root + newVertices.sum + 3 * newVertices.length := by
  induction newVertices with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- f1 - 4 f0 + 10 on the abstract double. The inputs state the boundary
edge count and which edges and vertices the coned chambers contribute. -/
theorem double_count {vertices internalEdges children chamberIncidences
    exteriorEdges doubleEdges doubleVertices : Nat}
    (boundary : exteriorEdges + 6 = 3 * vertices)
    (incidence : chamberIncidences = vertices + 3 * children)
    (edges : doubleEdges = exteriorEdges + internalEdges + chamberIncidences)
    (points : doubleVertices = vertices + children + 1) :
    (doubleEdges : Int) - 4 * doubleVertices + 10 =
      (internalEdges : Int) - children := by
  omega

structure Region where
  omitted : Nat
  interiorEdges : Nat
  hasNonstackedChamber : Bool

/-- The two topological inputs are the Lower Bound Theorem and its equality
case applied to a component after cuts at retained triangular sections. -/
def LocalBound (r : Region) : Prop :=
  0 ≤ (r.interiorEdges : Int) - r.omitted ∧
    (r.hasNonstackedChamber = true → (r.interiorEdges : Int) - r.omitted ≠ 0)

def surcharge (r : Region) : Nat := if r.hasNonstackedChamber then 1 else 0

theorem sum_region_bounds (regions : List Region)
    (localBounds : ∀ r ∈ regions, LocalBound r) :
    (regions.map Region.omitted).sum + (regions.map surcharge).sum ≤
      (regions.map Region.interiorEdges).sum := by
  induction regions with
  | nil => simp
  | cons r rest ih =>
    have ⟨nonneg, positive⟩ := localBounds r (by simp)
    have tail := ih (fun t ht => localBounds t (by simp [ht]))
    have first : r.omitted + surcharge r ≤ r.interiorEdges := by
      cases h : r.hasNonstackedChamber with
      | false => simp [surcharge, h]; omega
      | true =>
        have := positive h
        simp [surcharge, h]
        omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Side membership of a walk relative to one separating triangle. -/
def changes : Bool → List Bool → Nat
  | _, [] => 0
  | a, b :: rest => (if a = b then 0 else 1) + changes b rest

def lastSide : Bool → List Bool → Bool
  | a, [] => a
  | _, b :: rest => lastSide b rest

private theorem prepend_parity (a b c : Bool) (n : Nat)
    (tail : n % 2 = if b = c then 0 else 1) :
    ((if a = b then 0 else 1) + n) % 2 = if a = c then 0 else 1 := by
  cases a <;> cases b <;> cases c <;> simp at tail ⊢ <;> omega

theorem crossing_parity (start : Bool) (rest : List Bool) :
    changes start rest % 2 = if start = lastSide start rest then 0 else 1 := by
  induction rest generalizing start with
  | nil => simp [changes, lastSide]
  | cons b rest ih =>
    exact prepend_parity start b (lastSide b rest) (changes b rest) (ih b)

/-- A unique crossing forces the two endpoint cells onto opposite sides. -/
theorem single_crossing_separates {start : Bool} {rest : List Bool}
    (one : changes start rest = 1) : start ≠ lastSide start rest := by
  intro same
  have h := crossing_parity start rest
  rw [one, if_pos same] at h
  contradiction

/-- The retained bridge triangles each separate the path ends, so the tree
route bounds their count. Euler incidence supplies the cell count. -/
theorem path_cell_bound {vertices cells interiorEdges sections retained omitted
    route surchargeCount : Nat}
    (euler : cells + 3 = vertices + interiorEdges)
    (partition : retained + omitted = sections)
    (endpointRoute : retained ≤ route)
    (regionBound : omitted + surchargeCount ≤ interiorEdges) :
    vertices + sections + surchargeCount ≤ cells + 3 + route := by omega

theorem cycle_cell_bound {vertices cells interiorEdges sections surchargeCount : Nat}
    (euler : cells + 3 = vertices + interiorEdges)
    (regionBound : sections + surchargeCount ≤ interiorEdges) :
    vertices + sections + surchargeCount ≤ cells + 3 := by omega

#print axioms chamber_incidence_count
#print axioms double_count
#print axioms sum_region_bounds
#print axioms crossing_parity
#print axioms single_crossing_separates
#print axioms path_cell_bound
#print axioms cycle_cell_bound

end SectionCount
