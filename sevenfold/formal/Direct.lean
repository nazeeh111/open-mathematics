import Decode
import Boxes

/-! Uniform count of actual edge lists with cuboid-type links.
    This result no longer takes a tree, a nesting assumption, or a
    compressed word as input. Distances only enter the final corollary. -/
namespace Nets.Rim

structure Record where
  start : Int
  mates : List Nat
  deriving DecidableEq, Repr

def record (t : Placement) (P : Nat) : Record :=
  ⟨t.s,(List.range P).map (partner t.p 0)⟩

def Real (w : Word) (P : Nat) (r : Record) :=
  0 ≤ r.start ∧ r.start < (P:Int) ∧ ∃ g : Glue,
    Valid w r.start P g ∧ r.mates = (List.range P).map g.mate

theorem edgeBound (w F : Word) (P : Nat) (hf : Prim w F)
    (turn : ∀ s, F (s+P)-F s=4) :
    Few cap13 (Real w P) := by
  have per : ∀ s, w (s+P)=w s := by
    intro s
    have x := turn s
    have y := turn (s+1)
    rw [show s+1+P=s+P+1 by omega, hf, hf] at y
    omega
  apply (raw_bound w F P hf turn).image (fun t => record t P)
  rintro ⟨s,xs⟩ ⟨lo,hi,g,v,e⟩
  obtain ⟨p,a,b,c⟩ := v.read hf (turn s) (per s)
  refine ⟨⟨s,p⟩,⟨lo,hi,a,b⟩,?_⟩
  change xs=(List.range P).map g.mate at e
  subst xs
  unfold record
  congr 1
  exact List.map_congr_left (fun i h => c i (List.mem_range.mp h))

/-- Fix an intrinsic distance list from each possible gluing. It need
    only be correct on the realized ones. An arbitrary default elsewhere
    makes it a total function. -/
theorem dimensionBound (w F : Word) (P : Nat) (hf : Prim w F)
    (turn : ∀ s, F (s+P)-F s=4) (distances : Record → List Nat)
    (l : List Box) (nodup : l.Nodup)
    (cover : ∀ d ∈ l, ∃ r, Real w P r ∧ distances r=spectrum d) :
    l.length < 10^100 := by
  have a : Few cap13 (fun d => d ∈ l) := by
    apply (edgeBound w F P hf turn).image (fun r => recover (distances r))
    intro d q
    obtain ⟨r,h,e⟩ := cover d q
    exact ⟨r,h,by rw [e]; exact recover_box d⟩
  obtain ⟨b,h,f⟩ := a
  exact Nat.lt_of_le_of_lt (Nat.le_trans (nodup_size l b nodup f) h) googol

#print axioms edgeBound
#print axioms dimensionBound
end Nets.Rim
