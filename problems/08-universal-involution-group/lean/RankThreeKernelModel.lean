import CayleyTableModel
import CayleyPaths
import RankThreeData
import RankThreeLowerData

namespace UniversalInvolutionGroup.RankThreeKernelModel

open CayleyTableModel

abbrev Vertex := Fin 2048

private def wrap (i : Nat) : Vertex := ⟨i % 2048, Nat.mod_lt _ (by decide)⟩

def table : Table 3 2048 where
  zero := 0
  right u s := wrap (RankThreeData.neighbors (3 * u.val + s.val))
  left u s := wrap (RankThreeLowerData.leftNeighbors (3 * u.val + s.val))
  rep u := RankThreeData.representatives u.val

def parity (u : Vertex) : Nat := RankThreeLowerData.parities u.val

def markParity (s : Fin 3) : Nat := 2 ^ s.val

def shortParity (x : Nat) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4

private instance (x : Nat) : Decidable (shortParity x) := by
  unfold shortParity
  infer_instance

private def edgeOK (u : Vertex) (s : Fin 3) : Bool :=
  decide (table.right (table.right u s) s = u) &&
  decide (table.left (table.left u s) s = u) &&
  decide (parity (table.right u s) = parity u ^^^ markParity s) &&
  decide (table.left (table.right u s) 0 = table.right (table.left u 0) s) &&
  decide (table.left (table.right u s) 1 = table.right (table.left u 1) s) &&
  decide (table.left (table.right u s) 2 = table.right (table.left u 2) s)

private def rowOK (i : Nat) : Bool :=
  let u := wrap i
  edgeOK u 0 && edgeOK u 1 && edgeOK u 2 &&
  decide (rightWalk table table.zero (table.rep u) = u) &&
  decide (leftWalk table table.zero (table.rep u).reverse = u)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certificate : (List.range 2048).all rowOK = true := by decide +kernel

private theorem checkedRow (u : Vertex) : rowOK u.val = true :=
  List.all_eq_true.mp certificate _ (List.mem_range.mpr u.isLt)

private theorem unwrap (u : Vertex) : wrap u.val = u :=
  Fin.ext (Nat.mod_eq_of_lt u.isLt)

private theorem checkedEdge (u : Vertex) (s : Fin 3) : edgeOK u s = true := by
  have h := checkedRow u
  simp only [rowOK, unwrap, Bool.and_eq_true] at h
  match s with
  | 0 => exact h.1.1.1.1
  | 1 => exact h.1.1.1.2
  | 2 => exact h.1.1.2

theorem checked : Checked table where
  right_involutive := by
    intro u s
    have h := checkedEdge u s
    simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1
  left_involutive := by
    intro u s
    have h := checkedEdge u s
    simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.2
  commute := by
    intro u s t
    have h := checkedEdge u s
    simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    match t with
    | 0 => exact h.1.1.2
    | 1 => exact h.1.2
    | 2 => exact h.2
  right_rep := by
    intro u
    have h := checkedRow u
    simp only [rowOK, unwrap, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  left_rep := by
    intro u
    have h := checkedRow u
    simp only [rowOK, unwrap, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  gen_agree := by decide

private theorem parityEdge (u : Vertex) (s : Fin 3) :
    parity (table.right u s) = parity u ^^^ markParity s := by
  have h := checkedEdge u s
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

private def wordParity : List (Fin 3) → Nat
  | [] => 0
  | s :: rest => markParity s ^^^ wordParity rest

private theorem parityWalk (u : Vertex) (word : List (Fin 3)) :
    parity (rightWalk table u word) = parity u ^^^ wordParity word := by
  induction word generalizing u with
  | nil => exact (Nat.xor_zero _).symm
  | cons s rest ih =>
    rw [rightWalk, ih, parityEdge, Nat.xor_assoc]
    rfl

theorem parityMul (u v : Vertex) :
    parity (CayleyTableModel.mul table u v) = parity u ^^^ parity v := by
  have root : parity table.zero = 0 := by decide
  have p := parityWalk table.zero (table.rep v)
  rw [checked.right_rep, root, Nat.zero_xor] at p
  unfold CayleyTableModel.mul
  rw [parityWalk, ← p]

private def powerOK (i : Nat) : Bool :=
  let u := wrap i
  decide (square (CayleyTableModel.mul table) u = table.zero → shortParity (parity u)) &&
  decide (fourth (CayleyTableModel.mul table) u = table.zero ∨ parity u = 7)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem powerCertificate : (List.range 2048).all powerOK = true := by decide +kernel

private theorem checkedPower (u : Vertex) : powerOK u.val = true :=
  List.all_eq_true.mp powerCertificate _ (List.mem_range.mpr u.isLt)

private theorem xorNotSeven {x y : Nat} (hx : shortParity x) (hy : shortParity y) :
    x ^^^ y ≠ 7 := by
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;> decide

theorem pair (x y : Vertex)
    (hx : square (CayleyTableModel.mul table) x = table.zero)
    (hy : square (CayleyTableModel.mul table) y = table.zero) :
    fourth (CayleyTableModel.mul table) (CayleyTableModel.mul table x y) = table.zero := by
  have px := checkedPower x
  have py := checkedPower y
  have pxy := checkedPower (CayleyTableModel.mul table x y)
  simp only [powerOK, unwrap, Bool.and_eq_true, decide_eq_true_eq] at px py pxy
  rcases pxy.2 with h | h
  · exact h
  · rw [parityMul] at h
    exact (xorNotSeven (px.1 hx) (py.1 hy) h).elim

def model : Model 3 Vertex :=
  toModel table checked pair

theorem representativeWalk (u : Vertex) :
    CayleyPaths.walk model model.one (RankThreeData.representatives u.val) = u := by
  change CayleyPaths.walk model table.zero (table.rep u) = u
  have step_eq (v : Vertex) (s : Fin 3) : CayleyPaths.step model v s = table.right v s := by
    exact mul_gen table checked v s
  have walk_eq (v : Vertex) (word : List (Fin 3)) :
      CayleyPaths.walk model v word = rightWalk table v word := by
    induction word generalizing v with
    | nil => rfl
    | cons s tail ih =>
      rw [CayleyPaths.walk, rightWalk, step_eq, ih]
  rw [walk_eq]
  exact checked.right_rep u

#print axioms model
#print axioms representativeWalk

end UniversalInvolutionGroup.RankThreeKernelModel
