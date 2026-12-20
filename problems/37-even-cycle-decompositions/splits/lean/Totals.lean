import Regions

namespace Quartic.Shore

def total (gs : List Group) (f : Region → Nat) :=
  (gs.map (fun g => (g.regions.map f).sum)).sum

def targetCount (gs : List Group) := (gs.map Group.k).sum
def componentCount (gs : List Group) := (gs.map (fun g => g.regions.length)).sum + targetCount gs
def halfBoundary (gs : List Group) := total gs Region.d + 2*targetCount gs
def budget (gs : List Group) := (gs.map (fun g => cap g.k)).sum

private theorem costOne (xs : List Region) :
    (xs.map reserve).sum + 40*xs.length + (xs.map Region.m).sum =
      20*(xs.map Region.d).sum + 10*(xs.map Region.l).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := (each a).2.2.2.2
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem costTotal (gs : List Group) :
    total gs reserve + 40*componentCount gs + total gs Region.m =
      20*halfBoundary gs + 10*total gs Region.l := by
  induction gs with
  | nil => simp [total,componentCount,halfBoundary,targetCount]
  | cons a gs ih =>
    have h := costOne a.regions
    simp only [total,componentCount,halfBoundary,targetCount,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Aggregate data before substitution. The sum of ranks of the
    restricted dot products is twice the sum of the projection
    excesses. The variable surplus measures twice the positive
    outside margins. The visit counts on components are adjusted by two per
    selected four-edge shore. All dimensions are unscaled. -/
structure Bounds where
  gs : List Group
  low : Nat
  privateSites : Nat
  rank : Nat
  shortDim : Nat
  crossDim : Nat
  initial : Nat
  excessRank : Nat
  extraCounts : Nat
  crossVisits : Nat
  outside : Nat
  outsideD : Nat
  outsideL : Nat
  trails : Nat
  trailLength : Nat
  surplus : Nat
  sixEdge : Nat
  fourEdge : Nat
  quotient : rank + shortDim = low + privateSites
  visits : 2*low + 2*fourEdge = total gs Region.l + outsideL + crossVisits + trailLength
  four : 4*trails ≤ trailLength
  lift : 1+shortDim+halfBoundary gs =
    crossDim + privateSites + componentCount gs + trails
  listed : 4*crossDim + 2*outsideD + excessRank + 2*extraCounts ≤
    4*initial + 2*halfBoundary gs
  exceptions : 4*outside + surplus ≤ 2*outsideD+outsideL+sixEdge
  charged : budget gs + 40*initial ≤ 10*excessRank + 40*outside +
    10*surplus + 10*crossVisits + 20*extraCounts + total gs Region.m

/-- The graph counting argument, with the supplied geometric and
    rank bounds, gives the weighted packing threshold. -/
theorem estimate (b : Bounds) :
    2*(b.low+b.gs.length)+4 ≤ 4*b.rank+b.sixEdge + 2*b.fourEdge := by
  have paid : 20*b.gs.length ≤ total b.gs reserve + budget b.gs :=
    collective b.gs
  have cost := costTotal b.gs
  have q := b.quotient
  have v := b.visits
  have f := b.four
  have l := b.lift
  have r := b.listed
  have e := b.exceptions
  have c := b.charged
  omega

theorem six (b : Bounds) (bad : 2*b.rank < b.low + b.gs.length) :
    6 ≤ b.sixEdge + 2*b.fourEdge := by
  have := estimate b
  omega

end Quartic.Shore
