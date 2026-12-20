import Std

namespace Quartic.Shore

-- d is half a boundary, t counts internal trails using paired sites,
-- and l counts all visits to those sites on the internal trails.
theorem original (s d t e : Nat) (internal : e+d+t = 2*s) :
    4*s-2*e = 2*(d+t) := by omega

theorem smallB (d l t : Nat) (length : t ≤ l) (boundary : 2 ≤ d+t)
    (one : d+t=2 → d=0 → 6 ≤ l)
    (loop : d=1 → t=1 → 2 ≤ l) :
    4 ≤ 2*d+l ∨ (d=0 ∧ l=3 ∧ t=3) := by omega

-- The adjusted visit count includes two units if one chosen
-- component is a side of a nontrivial four-edge cut.
theorem chargedOutside (d l t : Nat) (length : t ≤ l)
    (boundary : 2 ≤ d+t) : 4 ≤ 2*d+(l+2) := by omega

theorem chargedInside (d l t : Nat)
    (bound : (2 ≤ d+t ∧ 2*t ≤ l) ∨ (4 ≤ d+t ∧ t ≤ l)) :
    6 ≤ 2*d+(l+2) := by omega

theorem largeConnected (d t l : Nat) (edgeCut : 3 ≤ d+t)
    (noSingle : 2*t ≤ l) : 6 ≤ 2*d+l := by omega

-- x and y count original singleton and nonsingleton components.
theorem largeDisconnected (d t l x y : Nat) (pieces : 2 ≤ x+y)
    (boundary : 2*x+3*y ≤ d+t) (length : t ≤ l)
    (size : d ≤ 1 → y = 0 → 5 ≤ x)
    (slots : x=1 → y=1 → d=0 → t=l → t ≤ 4) :
    6 ≤ 2*d+l := by omega

-- Each large group is handled separately, scaling its margin by 20.
structure Region where
  d : Nat
  l : Nat
  m : Nat
  big : 6 ≤ 2*d+l
  unpaired : m ≤ 2*d

def reserve (a : Region) := 20*a.d+10*a.l-40-a.m

theorem each (a : Region) :
    14 ≤ reserve a ∧ (4 ≤ a.d → 20 ≤ reserve a) ∧
    (a.m ≤ 4 → 16 ≤ reserve a) ∧ (a.m = 0 → 20 ≤ reserve a) ∧
    reserve a + 40 + a.m = 20*a.d+10*a.l := by
  have := a.big
  have j := a.unpaired
  unfold reserve
  omega

structure Group where
  regions : List Region
  k : Nat
  allSingle : regions = [] → 5 ≤ k
  noTarget : ∀ a, regions = [a] → a.d ≤ 3 → k=0 → a.m=0
  oneTarget : ∀ a, regions = [a] → a.d ≤ 3 → k=1 → a.m ≤ 4

def cap (k : Nat) := min 20 (4*k)

theorem net (g : Group) : 20 ≤ (g.regions.map reserve).sum + cap g.k := by
  unfold cap
  cases e : g.regions with
  | nil => have := g.allSingle e; omega
  | cons a as =>
    have h := each a
    cases as with
    | nil =>
      have x := g.noTarget a e
      have y := g.oneTarget a e
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      omega
    | cons b bs =>
      have := each b
      simp only [List.map_cons,List.sum_cons]
      omega

-- For partial targets, odd = 1 or 3 contacts, even = 2 contacts.
-- The Gram rank is twice e in the proof.
theorem partialCharge (odd even rank : Nat) (diagonal : odd ≤ rank)
    (offDiagonal : 0 < even → 2 ≤ rank) :
    cap (odd+even) ≤ 10*rank := by unfold cap; omega

theorem capped (p a b : Nat) : cap (p+a+b) ≤ cap p + 4*a + 4*b := by
  unfold cap
  omega

theorem highDegree (d : Nat) (h : 3 ≤ d) : 2*d ≤ 20*(d-2) := by omega

theorem columnCharge (q columns rank u a : Nat)
    (incidence : q ≤ 4*columns) (basis : columns ≤ 4*rank)
    (zero : rank + a ≤ u) : q ≤ 40*(u-a) := by omega

theorem visited (targets l : Nat) (two : targets ≤ 2*l) :
    4*targets ≤ 10*l := by omega

theorem wins (incidences wins centres : Nat)
    (early : incidences ≤ 5*wins) (degree : wins ≤ 4*centres) :
    incidences ≤ 20*centres := by omega

theorem collective (gs : List Group) :
    20*gs.length ≤ (gs.map (fun g => (g.regions.map reserve).sum)).sum +
                  (gs.map (fun g => cap g.k)).sum := by
  induction gs with
  | nil => simp
  | cons a gs ih =>
    have h := net a
    simp only [List.length_cons,List.sum_cons,List.map_cons]
    omega

end Quartic.Shore
