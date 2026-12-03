import RankThreeExact
import ParityBlockData
import Residual

namespace UniversalInvolutionGroup.ParityBlock

open RankThreeKernelModel (Vertex parity table model)
open RankThreeExact

def index (i : Nat) : Vertex := ⟨i % 2048, Nat.mod_lt _ (by decide)⟩

def product : Vertex → Vertex → Vertex := CayleyTableModel.mul table
def identity : Vertex := table.zero
abbrev isInvolution (x : Vertex) : Prop := square product x = identity
abbrev distinctNonzero (x y : Vertex) : Prop :=
  parity x ≠ 0 ∧ parity y ≠ 0 ∧ parity x ≠ parity y

/-- The parity-one or parity-two layers. -/
def smallWeight (x : Vertex) : Prop := 1 ≤ parity x ∧ parity x ≤ 6

instance (x : Vertex) : Decidable (smallWeight x) := by
  unfold smallWeight
  infer_instance

def commOfInvolutions (x y : Vertex) : Vertex := square product (product x y)

def covered (x : Vertex) : Prop :=
  isInvolution x ∨
    (∃ u v, isInvolution u ∧ isInvolution v ∧ distinctNonzero u v ∧ product u v = x) ∨
    (∃ p q v, isInvolution p ∧ isInvolution q ∧ isInvolution v ∧
      distinctNonzero p q ∧ distinctNonzero p v ∧ product (commOfInvolutions p q) v = x)

def rowOK (i : Nat) : Bool :=
  let x := index i
  let (kind, j, k, l) := witnessData i
  let u := index j
  let v := index k
  let w := index l
  !decide (smallWeight x) ||
    match kind with
    | 1 => decide (square product x = identity)
    | 2 => decide (square product u = identity ∧ square product v = identity ∧
        distinctNonzero u v ∧ product u v = x)
    | 3 => decide (square product u = identity ∧ square product v = identity ∧
        square product w = identity ∧ (parity u ≠ 0 ∧ parity v ≠ 0 ∧ parity u ≠ parity v) ∧
        (parity u ≠ 0 ∧ parity w ≠ 0 ∧ parity u ≠ parity w) ∧
        product (commOfInvolutions u v) w = x)
    | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem certificate : (List.range 2048).all rowOK = true := by decide +kernel

end UniversalInvolutionGroup.ParityBlock
