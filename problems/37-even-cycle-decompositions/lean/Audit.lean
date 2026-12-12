import Passages
import Duality
import Six

namespace Audit

open Passages
example {p q out : Profile} (glue : Series p q out)
    (x : Good p) (y : Good q) : Good out ∧ Flexible out := series glue x y
example {p : Profile} (recognition : Derived p) :
    p.cap false ∨ p.x false ∨ p.y false := closure recognition
example {p : Profile} (tests : LocalTests p) : Good p ∧ Flexible p := lift tests
#print axioms Passages.series
#print axioms Passages.lift
#print axioms Passages.closure
#print axioms Passages.splice

open Quartic
example {V E : Type} (G : System V E) (S : List V) (h : Chain E → Bool)
    (onto : ∀ z : V → Bool × Bool, ∃ x, G.Even x ∧ ∀ v ∈ S, G.atSite x v = z v)
    (span : ∃ z, ∀ x, G.Even x → h x = G.sum x z S) :
    G.Partition h (fun _ => true) :=
  System.decomposition (sites := S) onto span
#print axioms Quartic.System.layers
#print axioms Quartic.System.decomposition
example {V E : Type} (G : System V E) (S : List V) (h : Chain E → Bool)
    (graph : G.Graph) (onto : G.onto S) (span : G.represented S h) :
    G.CyclePartition h total :=
  System.simpleDecomposition graph onto span
#print axioms Quartic.System.simple
#print axioms Quartic.System.simpleDecomposition
example {V E : Type} (G : System V E) (vs : List V) (h : Chain E → Bool)
    (l : System.Listing vs) (g : G.Graph) (lin : AdditiveOn G.Even h) :
    G.TwoLayers h ↔ G.TwoSpans vs h :=
  System.twoLayerCriterion l g lin
example {V E : Type} (G : System V E) (vs : List V) (h : Chain E → Bool)
    (l : System.Listing vs) (g : G.Graph) (r : G.TwoSpans vs h) :
    G.CyclePartition h total :=
  System.disjointDecomposition l g r
#print axioms Quartic.annihilator
#print axioms Quartic.System.liftOrthogonal
#print axioms Quartic.System.orthogonal
#print axioms Quartic.System.twoLayerCriterion
#print axioms Quartic.System.disjointDecomposition
example {p q : Six.Profile} (coherent : Six.Core p) (expanded : Six.Built q) :
    ∃ i, i < 60 ∧ p i ∧ q i := Six.close coherent expanded
#print axioms Six.preserve
#print axioms Six.validSequence
#print axioms Six.close
end Audit
