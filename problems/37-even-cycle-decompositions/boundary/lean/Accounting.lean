import Charge

namespace Boundary.Sum
open Boundary.Charge

def large (gs : List Group) (f : Large → Nat) :=
  (gs.map fun g => (g.parts.map f).sum).sum

def caps (gs : List Group) := (gs.map (fun g => cap g.x)).sum
def portTargets (gs : List Group) := (gs.map Group.y).sum

theorem reserveTotal (as : List Large) :
    (as.map reserve).sum + (as.map Large.free).sum = 8*(as.map Large.twiceM).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have := (one a).2.2.2.2
    simp only [List.map_cons,List.sum_cons]
    omega

theorem allLarge (gs : List Group) :
    large gs reserve + large gs Large.free = 8 * large gs Large.twiceM := by
  induction gs with
  | nil => simp [large]
  | cons g gs ih =>
    have := reserveTotal g.parts
    simp only [large,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem contributions (gs : List Group) :
    16*gs.length + large gs Large.free ≤
      8*large gs Large.twiceM + 5*portTargets gs + caps gs := by
  have ag := allGroups gs
  have eq := allLarge gs
  unfold large caps portTargets at *
  omega

/-- All component charges, payments and rank excesses are doubled.
    The rank and dimension data are ordinary natural numbers.
    kernels is one with ports and two when there is no deleted graph.
    The fields vA and vN include visits on port edges. -/
structure Data where
  groups : List Group
  deficit : Nat
  p : Nat
  s : Nat
  subS : Nat
  subT : Nat
  kernels : Nat
  assignments : Nat
  initial : Nat
  d : Nat
  a : Nat
  n : Nat
  bA : Nat
  bN : Nat
  eA : Nat
  eN : Nat
  ports : Nat
  vA : Nat
  vN : Nat
  trails : Nat
  opened : Nat
  lengths : Nat
  crossV : Nat
  loss : Nat
  excess : Nat
  waste : Nat
  portPaid : Nat
  nPaid : Nat
  raiseA : Nat
  raiseN : Nat
  score : Nat
  formula : deficit + p + 2*s = groups.length + subS + subT
  external : bA + ports = 2*d
  lifts : subS + subT + kernels + 2*d =
    assignments + 2*s + 2*a + 2*trails + opened
  visits : 2*p = vA + vN + crossV + lengths
  order : 2*assignments + 2*eA + bN + excess + waste ≤ 2*initial + 2*d + ports
  outside : loss + initial + eN = 2*n
  largeCharges : large groups Large.twiceM + portPaid + 4*a =
    bA + vA + 2*eA + raiseA
  outsideCharges : nPaid + 4*n = bN + vN + 2*eN + raiseN
  portCharge : portTargets groups ≤ portPaid
  payTargets : caps groups ≤ 16*loss + 8*excess + 8*nPaid +
    8*(crossV + waste) + large groups Large.free + 3*portTargets groups
  payAll : 4*trails + 2*opened + raiseA + raiseN ≤ lengths + score

theorem account (x : Data) :
    2*x.deficit + 2*x.kernels + large x.groups Large.twiceM + x.portPaid +
      x.nPaid + 2*x.loss + x.excess + x.waste + x.crossV ≤ x.score + 2*x.groups.length := by
  have := x.formula
  have := x.external
  have := x.lifts
  have := x.visits
  have := x.order
  have := x.outside
  have := x.largeCharges
  have := x.outsideCharges
  have := x.payAll
  omega

theorem packing (x : Data) :
    2*x.deficit + 2*x.kernels ≤ x.score := by
  have := contributions x.groups
  have := x.portCharge
  have := x.payTargets
  have := account x
  omega

theorem withPorts (x : Data) (ker : x.kernels=1) (crit : 0 < x.deficit) :
    4 ≤ x.score ∧ (x.score ≤ 4 → x.deficit=1) := by
  have := packing x
  omega

theorem withoutPorts (x : Data) (ker : x.kernels=2) (crit : 0 < x.deficit) :
    6 ≤ x.score := by
  have := packing x
  omega

end Boundary.Sum
