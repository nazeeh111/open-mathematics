import Ordinary
import Nested

/- The structural inputs specify the selected vectors, their span and
   the projection after deletion. The conclusion uses the actual edge
   count of each cycle in the incidence graph. -/
namespace Quartic.System
noncomputable section

variable {V E L : Type} {G : System V E} {vs : List V}

structure Realization (G : System V E) (d : Boundary.Nested.Data L)
    (C X : V → Bool) (q : Chain E → Bool) where
  projection : Chain E → L
  occupied : L → V → Bool
  restrict : ∀ x, G.Even x → ∀ v,
    occupied (projection x) v = (!C v && G.supportBit x v)
  projects : ∀ x, G.Even x → d.U (projection x)
  closed : ∀ x, G.Even x → (∀ v, C v = true → G.supportBit x v = false) →
      d.W (projection x)
  factor : ∀ x, G.Even x → q x = d.h (projection x)
  inLeft : ∀ y, (∀ v, X v = false → occupied y v = false) → d.X y
  inRight : ∀ y, (∀ v, X v = true → occupied y v = false) → d.Y y

variable {d : Boundary.Nested.Data L} {C X : V → Bool} {q : Chain E → Bool}

theorem nestedSplit (b : G.Realization d C X q) :
    G.Split (fun v => C v || X v) q := by
  intro side x ex h
  refine Boundary.Nested.lift d C X G.supportBit b.occupied G.Even b.projection q
    b.restrict b.projects b.closed b.factor b.inLeft b.inRight side x ex ?_
  intro v hv
  rw [supportBit,h v hv]
  rfl

theorem nestedWeighted (g : G.Graph) (list : Listing vs)
    (lin : AdditiveOn G.Even q) (b : G.Realization d C X q) :
    G.TwoLayers q ∧ G.CyclePartition q total :=
  ⟨layersOfSplit list g lin (nestedSplit b),cyclesOfSplit list g lin (nestedSplit b)⟩

theorem nestedOrdinary (g : G.Graph) (list : Listing vs) (nd : G.edges.Nodup)
    (b : G.Realization d C X (fun x => BitSum (G.supportBit x) vs)) :
    G.CyclePartition (fun x => decide (weight G.edges x % 2 = 1)) total :=
  evenCycles g list nd (fun v => C v || X v) (nestedSplit b)

end
end Quartic.System
