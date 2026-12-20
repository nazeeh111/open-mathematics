import Five
import Cumulant
import Return
import Series

open Triples
section
variable {V E : Type} {g : Graph V E} {a b c : V} {p q : Part E}

example (P : g.Path a b p) (Q : g.Path a b q) (d : Apart p q)
    (inter : ∀ v, g.Live p v → g.Live q v → v = a ∨ v = b) :
    g.Cycle (union p q) :=
  Graph.splice P Q d inter

example (d : g.Boundary p q a b c) (x y z i j k : Bool)
    (l : g.Offers p a b c x y z) (r : g.Offers q a b c i j k) :
    g.Decomposed (union p q) :=
  Graph.close d l r

example {l r : Profile} (d : g.Boundary p q a b c) (L : Built l) (R : Built r)
    (lm : Models g p a b c l) (rm : Models g q a b c r) :
    g.Decomposed (union p q) :=
  assemble d L R lm rm
end

#print axioms Triples.Graph.splice
#print axioms Triples.Graph.balancedSplice
#print axioms Triples.Graph.closeTwo
#print axioms Triples.Graph.closeThree
#print axioms Triples.Graph.close
#print axioms Triples.five
#print axioms Triples.propagate
#print axioms Triples.assemble
#print axioms Triples.Five.turns
#print axioms Triples.Five.pairs
#print axioms Triples.Five.negativeControl

section
open Quartic
variable {V E : Type} {G : Quartic.System V E} {a b : Chain E}

example (graph : G.Graph) (listing : Quartic.System.Listing G.edges)
    (ha : Cut G a) (hb : Cut G b) (eqs : GoodPair G a b) :
    G.CyclePartition (fun x => BitSum x G.edges) total :=
  cutPartition graph listing ha hb eqs

#print axioms Quartic.allMem
#print axioms Quartic.getFlows
#print axioms Quartic.flowPartition
#print axioms Quartic.cutPartition
#print axioms Quartic.parityLength
end

section
open Quartic Quartic.Counting
variable {V E : Type} {G : Quartic.System V E} {vs : List V}

example (graph : G.Graph) (vertices : Quartic.System.Listing vs)
    (edges : Quartic.System.Listing G.edges) (edge : E)
    (even : G.edges.length % 2 = 0)
    (count : ¬ 9 ∣ chiFour G (palettes vs)) :
    G.CyclePartition (fun s => BitSum s G.edges) total :=
  fourColours graph vertices edges edge even count

#print axioms Quartic.Counting.modThree
#print axioms Quartic.Counting.product
#print axioms Quartic.Counting.nine
#print axioms Quartic.Counting.realizeCut
#print axioms Quartic.Counting.properProject
#print axioms Quartic.Counting.countFour
#print axioms Quartic.Counting.fromCount
#print axioms Quartic.Counting.fourColours
#print axioms Quartic.Cumulants.rowSum
#print axioms Quartic.Cumulants.obstruction
#print axioms Quartic.Cumulants.strong
#print axioms Quartic.Cumulants.ordinary
end

section
open Branches
example (ts : List Pair) (len : odd ts = true) (par : spl ts = false)
    (hit : ∃ t ∈ ts, Split t = true) :
    ∃ i, Span ts i i :=
  returnCycle ts len par hit

#print axioms Branches.tree
#print axioms Branches.atPort
#print axioms Branches.cycle
#print axioms Branches.returnCycle
end

#print axioms FourPorts.shiftS
#print axioms FourPorts.shiftF
#print axioms FourPorts.shiftGood
#print axioms FourPorts.series
