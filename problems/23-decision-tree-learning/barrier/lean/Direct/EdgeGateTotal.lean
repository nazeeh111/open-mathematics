import Direct.EdgeGateLedger
import Direct.EdgeGatePeakTrace
import Direct.EdgeGateBank
import Direct.EdgeGateInterpolate
import Direct.EdgeGatePrune

/-! The integer profile inequality from the two comparison traces. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

set_option exponentiation.threshold 1024
variable {X Y I U : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq U] [Fintype U]
    {E : Finset (Finset X)} {V : Finset X} {N : Y → Finset Y}
    {touch : X → Finset Y} {base H : Finset Y} {k b : Y → ℕ}
    {n v : ℕ} {C : Finset (Labels E V touch base)}
    {a : Labels E V touch base → ℕ} {f g : Fb U}

/-- Each column has a comparison run that takes the smaller
available ratio at block splits and the smaller branch at a weak
zero. At most the very last weak zero escapes the halving. -/
def ceilingTrace (N : Y → Finset Y) (H : Finset Y) (k b : Y → ℕ)
    (v : ℕ) (A : Finset Y) (e : ℕ) :=
  ∃ S Z O w m, Receipt N A S Z O k b e ∧ Track H b v w m (Z.card-1) ∧
    S ⊆ H ∧ (∀ i ∈ S, w i = 1) ∧ 1 ≤ m

theorem graph_bound (L : Finset I) (mass : I → Labels E V touch base → ℕ)
    {tag : U → U} {v' : ℕ} (pos : 0 < n) (large : 2 ≤ v)
    (tree : Counted tag g v' L.card) (pruning : v' ≤ v) (width : thin tag g 4)
    (total : ∀ p ∈ C, ∑ i ∈ L, mass i p = n)
    (r : ∀ i ∈ L, Row E V touch base N H k b n C a (mass i))
    (d : ∀ p ∈ C, ceilingTrace N H k b v p.active (a p))
    (space : v ≤ Direct.Crown.V f)
    (saved : ∀ i ∈ H, v < 2*b i → 2^(k i+260) ≤ capital f) :
    2^240 * (∑ p ∈ C, 2^(a p)) ≤ capital f := by
  have s := (Nat.pow_le_pow_left space 512).trans (capital_low f)
  refine interpolate C a (by omega : 0 < v) s ?_
      (from_rows L mass pos ((tree.bound width).trans (Nat.mul_le_mul_left 4 pruning)) total r)
  intro p hp
  obtain ⟨S,Z,O,w,m,h,t,l,endpoints,good⟩ := d p hp
  exact h.peak t l endpoints good large s saved

end Direct.GraphGate
