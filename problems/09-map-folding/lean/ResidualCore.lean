import SeparateRuns
import WordSound
import ExactSupport
import GateMiddle
import LatestPeel
import TerminalBranch

/-! A missed physical input forces an irreducible core. All conditions
are necessary together, in the same core, with no extra hypotheses on the input. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- Restrictions inherited from a shortest active path without a weave. All quantifiers below
refer to the actual rank order of this core. -/
structure Residual (r : Road) : Prop extends r.Core where
  missing : ¬r.Paper
  shorter : ActiveBefore r.len
  noOnly : ∀ i j, ¬r.Only i j
  noSingle : ∀ i j, ¬r.Single i j
  covered : r.Gate → ¬r.Uncovered
  noClip : ∀ i j, r.Sealed i j → r.Clip i (j+1) → 0<i → j+1<r.len →
    r.straight i → r.straight j → r.dir i=false → r.dir j=false → False
  twig : ∃ i, r.Twig i
  split : ∀ i, r.Twig i → r.splitTips i
  latest : ∃ i k, r.Latest i k
  blocked : ∀ i, r.Isolated i → ¬r.PairedLeaves i ∧ r.SeparateRepeats i

theorem Core.residual (c : r.Core)
    (d : ∃ i, i<r.len ∧ r.straight i ∧ r.level i ≠ 1)
    (w : ∀ i j, ¬r.Only i j) (ih : ActiveBefore r.len) (h : ¬r.Paper) :
    r.Residual := by
  obtain ⟨i,u,s,e⟩ := d
  obtain ⟨p,t⟩ := c.twig u s e
  have split (x : Nat) (q : r.Twig x) := (q.reduction c w ih).resolve_left h
  obtain ⟨a,b,k,_,v,l,_,_,_,z,f⟩ := split p t
  refine ⟨c,h,ih,w,fun _ _ g => h (g.used c ih),
    fun g y => h (g.solve y ih),
    fun _ _ x y l1 l2 u1 u2 t1 t2 => h (x.flatten y c l1 l2 u1 u2 t1 t2 ih),
    ⟨p,t⟩,split,c.good.latest (by omega : k<r.len) z f,?_⟩
  intro j g
  have b : ¬r.PairedLeaves j := fun y => h (g.solve c y ih)
  exact ⟨b,g.repetitions c b⟩

theorem Residual.noSupport (d : r.Residual) :
    ¬Supports (marks (r.base 0) r.word) :=
  fun s => d.missing (d.toCore.of_support s)

theorem no_missed (f : ∀ r : Road, ¬r.Residual) : PeakPaths := by
  apply peak_of_core
  intro r c d w ih
  exact Classical.byContradiction fun h => f _ (c.residual d w ih h)

end Morgan.Bank.Road

namespace Morgan.Packed
open Bank Road ThreeRows.Bounded.Bits ThreeRows.Rectangles

theorem missed (w : Word) (h : atHeight 2 w) (q : ¬Boundary.marked w) :
    ∃ r : Road, r.Residual := by
  apply Classical.byContradiction
  intro no
  exact q (from_peaks (no_missed (fun r d => no ⟨r,d⟩)) w h)

#print axioms missed
end Morgan.Packed
