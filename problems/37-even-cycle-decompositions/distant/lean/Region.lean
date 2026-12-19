import Account
import Balls

namespace Quartic.Region
open Quartic.Budget

/-- Bound from trimming a shore. f is the size of the forest away
from the deleted cycle, u is the size of the full shore and k is
the number of trees at the cycle. -/
theorem smallShore (u f k t : Nat) (charge : f+u+k ≤ t)
    (proper : k=0 → f=u) (small : t ≤ 10) : u ≤ 9 := by omega

theorem oneComponent (order kept lost other : Nat) (big : 128 < order)
    (retained : order ≤ kept+lost+other)
    (small : lost ≤ 32) (rest : other ≤ 32) : order < 2*kept := by omega

theorem markRemains (l marks lost a b : Nat)
    (girth : 48 ≤ l) (paths : l ≤ marks+2)
    (charge : lost ≤ a+b) (cut1 : a ≤ 16) (cut2 : b ≤ 16) :
    lost < marks := by omega

/-- p is a nonsingleton component of the paired graph.
A is the number of its vertices in the region. -/
theorem componentLimit (a : Data) (pos : 1 ≤ a.delta) (bound : sumP gain a.gs ≤ 7)
    {g : Group} (inG : g ∈ a.gs) {p : Part} (inP : p ∈ g.xs)
    (A boundary : Nat) (charge : boundary ≤ p.b + 2*p.l)
    (cycles : Type) (markParity : cycles → Bool)
    (detector : boundary ≤ 16 → 32 < A → ∃ z, markParity z = true)
    (balanced : ∀ z, markParity z = false) :
    A+p.l ≤ 40 := by
  obtain ⟨h,i⟩ := eachCost a pos bound inG inP
  have small : A ≤ 32 := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,x1⟩ := detector (by omega) (by omega)
    rw [balanced x] at x1
    contradiction
  omega

theorem spread (k : Nat) (large : k ≥ 37) :
    123284*(k+1)+976 < 4*2^k := by
  suffices h : ∀ m : Nat, 123284*(37+m+1)+976 < 4*2^(37+m) by
    simpa [Nat.add_sub_of_le large] using h (k-37)
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.add_succ 37 m, Nat.pow_succ]
    omega

/-- The cap on clean incidences contradicts the required population.
k is the floor of the binary logarithm of the region size. -/
theorem noFailure (a : Data) (pos : 1 ≤ a.delta)
    (bound : sumP gain a.gs ≤ 7)
    (high : ∀ g ∈ a.gs, ∀ p ∈ g.xs, High p)
    (s k l boundary n groups smallGroups nonsingle clean : Nat)
    (loglo : 2^k ≤ s) (logbig : 37 ≤ k)
    (outer : boundary ≤ 384*(k+1)) (length : l ≤ 5*(k+1))
    (kept : n+l = s) (edges : groups ≤ boundary)
    (pairs : 2*smallGroups ≤ sumP few a.gs)
    (cover : nonsingle ≤ 40*groups + sumP few a.gs + 8*smallGroups + a.x)
    (dirty : n ≤ clean + nonsingle + 2*a.x)
    (incidences : 4*clean ≤ a.hit + boundary + 4*nonsingle) :
    False := by
  obtain ⟨_,_,cross,targets,_,_⟩ := near a pos bound
  have maxSmall := counted a pos bound high
  have lower := spread k logbig
  omega

end Quartic.Region
