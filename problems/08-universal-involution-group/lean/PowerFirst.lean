import PowerTest
import PowerCover

/-! The six independent coordinates in layer two force sparsity in
layer one, without imposing a restriction on later coordinates. -/

namespace UniversalInvolutionGroup.PC.Power.Batch

open Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

def layerTwo (x : Index → Nat) (i : Index) : Nat :=
  match i.val with
  | 4 => x 0 &&& x 1
  | 5 => x 0 &&& x 2
  | 6 => x 0 &&& x 3
  | 7 => x 1 &&& x 2
  | 8 => x 1 &&& x 3
  | 9 => x 2 &&& x 3
  | _ => 0

theorem prefix_checked : checkBatch (sqList prefixCols) (layerTwo prefixCols) = true := by
  decide +kernel

variable {A : Type} (C : Coordinates table A)

theorem layer_pair (i j u : Index) (hi : table.weight i = 1) (hj : table.weight j = 1)
    (hu : table.weight u = 2)
    (test : layerTwo prefixCols u = (prefixCols i &&& prefixCols j)) (x : Index → Bool) :
    sqBit C u (input x) = (x i && x j) := by
  have prod : Form table.weight 2 (fun z => z i && z j) :=
    .lift (.prod (.var i) (.var j)) (by omega)
  have sq := square_form C u
  rw [hu] at sq
  refine sparse_interpolation (P := fun _ => True) (fun _ _ _ _ => trivial)
    letters nd_letters sq prod ?_ x trivial
  intro y _ cy
  obtain ⟨k,_,rfl⟩ := prefix_cover y cy
  rw [sq_checked C k prefix_checked]
  simp [bit, test, Nat.testBit_and]

theorem first_sparse (x : Index → Bool)
    (hs : ∀ i, sqBit C i (input x) = false) : Compatible marksBefore x := by
  have lose (i j u : Index) (hi : table.weight i = 1) (hj : table.weight j = 1)
      (hu : table.weight u = 2)
      (test : layerTwo prefixCols u = (prefixCols i &&& prefixCols j))
      (hjx : x j = true) : x i = false := by
    simpa [layer_pair C i j u hi hj hu test, hjx] using hs u
  intro j hj i hi
  unfold marksBefore at hi
  split at hi <;> simp at hi
  · have hj1 : j = 1 := Fin.ext (by assumption)
    subst j; subst i
    exact lose 0 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl hj
  · have hj2 : j = 2 := Fin.ext (by assumption)
    subst j
    rcases hi with rfl | rfl
    · exact lose 0 2 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl hj
    · exact lose 1 2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl hj
  · have hj3 : j = 3 := Fin.ext (by assumption)
    subst j
    rcases hi with rfl | rfl | rfl
    · exact lose 0 3 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl hj
    · exact lose 1 3 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl hj
    · exact lose 2 3 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl hj

#print axioms first_sparse
end UniversalInvolutionGroup.PC.Power.Batch
