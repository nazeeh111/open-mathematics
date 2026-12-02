import Lean

namespace DecisionTreeLearning.GreedyGate

/-- A necessary condition for returning a candidate among the top `budget`
scores. Competitors tied with the candidate do not count. -/
abbrev topEligible (budget : Nat) (candidate : Int) (competitors : List Int) : Prop :=
  (competitors.filter (fun score => candidate < score)).length < budget

/-- The remaining distinct data coordinates share score `high`. Even
after its adjustment, the gate or fallback candidate ranks strictly
below them. Other coordinates can only increase the number ranked
above it. All scores can be scaled by a common positive denominator. -/
theorem gateRankForcesData (width budget taken : Nat) (high low adjustment : Int)
    (otherScores : List Int) (validBudget : budget ≤ width)
    (strict : low + adjustment < high)
    (selected : topEligible budget (low + adjustment)
      (List.replicate (width - taken) high ++ otherScores)) :
    width - budget + 1 ≤ taken := by
  unfold topEligible at selected
  simp [List.filter_append, strict] at selected
  omega

/-- The first gate-or-fallback exit of an untouched layer. `taken` counts
distinct data coordinates queried in that layer before this exit. The
score list records one competitor per remaining coordinate. -/
structure LayerExit (width budget : Nat) where
  taken : Nat
  high : Int
  low : Int
  adjustment : Int
  otherScores : List Int
  strict : low + adjustment < high
  selected : topEligible budget (low + adjustment)
    (List.replicate (width - taken) high ++ otherScores)

private theorem layerQuerySum (width budget : Nat) (validBudget : budget ≤ width)
    (layers : List (LayerExit width budget)) :
    layers.length * (width - budget + 1) ≤ (layers.map LayerExit.taken).sum := by
  induction layers with
  | nil => simp
  | cons layer layers ih =>
    have here := gateRankForcesData width budget layer.taken layer.high layer.low layer.adjustment
      layer.otherScores validBudget layer.strict layer.selected
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    rw [Nat.add_comm layer.taken]
    exact Nat.add_le_add ih here

/-- If at most `prefixLength` of `height` disjoint layers were touched during
the arbitrary prefix, a fallback path that supplies an exit for every
untouched layer has at least this many distinct data queries after the
prefix. The accounting hypothesis embeds the per-layer counts into
the total path count. -/
theorem fallbackQueryLowerBound (height prefixLength width budget totalQueries : Nat)
    (validBudget : budget ≤ width) (layers : List (LayerExit width budget))
    (untouched : height - prefixLength ≤ layers.length)
    (accounting : (layers.map LayerExit.taken).sum ≤ totalQueries) :
    (height - prefixLength) * (width - budget + 1) ≤ totalQueries := by
  calc
    (height - prefixLength) * (width - budget + 1) ≤ layers.length * (width - budget + 1) :=
      Nat.mul_le_mul_right _ untouched
    _ ≤ (layers.map LayerExit.taken).sum := layerQuerySum width budget validBudget layers
    _ ≤ totalQueries := accounting

/-- Count ambient assignments in a disjoint list of fallback leaves. A
leaf at depth `d` fixes `d` independent binary coordinates, so its mass
numerator over the common denominator `2 ^ ambient` is `2 ^ (ambient - d)`.
After clearing that denominator, a depth floor `floor` bounds total
probability by the leaf count divided by `2 ^ floor`. -/
theorem fallbackMassBound (ambient floor : Nat) (depths : List Nat)
    (validFloor : floor ≤ ambient) (deep : ∀ d ∈ depths, floor ≤ d) :
    (depths.map (fun d => 2 ^ (ambient - d))).sum * 2 ^ floor ≤
      depths.length * 2 ^ ambient := by
  have sumBound : (depths.map (fun d => 2 ^ (ambient - d))).sum ≤
      depths.length * 2 ^ (ambient - floor) := by
    induction depths with
    | nil => simp
    | cons d ds ih =>
      have exponentBound : ambient - d ≤ ambient - floor := by
        have bound := deep d (by simp)
        omega
      have head := Nat.pow_le_pow_right (by decide : 0 < 2) exponentBound
      have tail := ih (fun n hn => deep n (by simp [hn]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (ds.length * 2 ^ (ambient - floor))]
      exact Nat.add_le_add head tail
  calc
    _ ≤ (depths.length * 2 ^ (ambient - floor)) * 2 ^ floor :=
      Nat.mul_le_mul_right _ sumBound
    _ = depths.length * 2 ^ ambient := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel validFloor]

/-- Each pair records an antichain cell's event count and its total count.
The disjoint-cell hypothesis bounds the sum of total cell counts by the
ambient count. If the event occupies at least half of the ambient set,
cells with posterior at most one eighth cover at most one quarter of
the event. -/
theorem antichainPosteriorBound (ambient eventCount : Nat) (cells : List (Nat × Nat))
    (eventMass : ambient ≤ 2 * eventCount)
    (disjointMass : (cells.map Prod.snd).sum ≤ ambient)
    (lowPosterior : ∀ cell ∈ cells, 8 * cell.1 ≤ cell.2) :
    4 * (cells.map Prod.fst).sum ≤ eventCount := by
  have aggregate : 8 * (cells.map Prod.fst).sum ≤ (cells.map Prod.snd).sum := by
    clear disjointMass
    induction cells with
    | nil => simp
    | cons cell cells ih =>
      have head := lowPosterior cell (by simp)
      have tail := ih (by
        intro other member
        exact lowPosterior other (by simp [member]))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add head tail
  omega

#print axioms gateRankForcesData
#print axioms fallbackQueryLowerBound
#print axioms fallbackMassBound
#print axioms antichainPosteriorBound

end DecisionTreeLearning.GreedyGate
