import OrderCNF
import PropagationObstruction

namespace MapFolding.PageSupport

private def sideId : Side → Nat
  | .right => 0
  | .left => 1
  | .bottom => 2
  | .top => 3

private def physicalEdges (mv : Assignment n) : List (Nat × Nat × Nat) :=
  (segments n).map fun s =>
    let e := mv.segment s
    (e.lower.1.val*n+e.lower.2.val,e.upper.1.val*n+e.upper.2.val,sideId e.side)

-- Check a row-major rank table against all arrows and the selected pages.
def accepts (mv : Assignment n) (test : Nat → Bool) (r : Array Nat) : Bool :=
  let edges := physicalEdges mv
  r.size == 3*n && (List.range (3*n)).all (fun i => r.toList.contains i) &&
    edges.all (fun (a,b,_) => r[a]! < r[b]!) &&
    edges.all fun (a,b,p) => edges.all fun (c,d,q) =>
      p != q || !test p || !(r[a]! < r[c]! && r[c]! < r[b]! && r[b]! < r[d]! ||
        r[c]! < r[a]! && r[a]! < r[d]! && r[d]! < r[b]!)

def five := OrderCNF.physicalAssignment 5 "0000011011100011001000".toList.toArray
private def triples : Array (Array Nat) := #[#[0,8,7,9,10,1,5,6,4,3,14,12,11,13,2],#[0,10,7,8,9,1,2,6,5,4,14,13,11,12,3],#[0,10,7,8,9,4,5,6,3,2,13,12,11,14,1],#[0,10,7,8,9,1,3,6,5,4,13,12,11,14,2]]

set_option maxHeartbeats 8000000 in
theorem five_proper_subsets : ∀ p : Fin 4,
    accepts five (fun q => q != p.val) triples[p.val]! = true := by decide

theorem five_impossible : ¬ ∃ below, ValidStack five below := by
  rintro ⟨below,h⟩
  have tr := @h.2.1
  have e0_5 : below (0,0) (1,0) := h.2.2.2.1 (.inl (0,0))
  have e5_6 : below (1,0) (1,1) := h.2.2.2.1 (.inr (1,0))
  have e6_7 : below (1,1) (1,2) := h.2.2.2.1 (.inr (1,1))
  have e7_2 : below (1,2) (0,2) := h.2.2.2.1 (.inl (0,2))
  have e2_1 : below (0,2) (0,1) := h.2.2.2.1 (.inr (0,1))
  have e8_7 : below (1,3) (1,2) := h.2.2.2.1 (.inr (1,2))
  have e2_3 : below (0,2) (0,3) := h.2.2.2.1 (.inr (0,2))
  have e7_12 : below (1,2) (2,2) := h.2.2.2.1 (.inl (1,2))
  have e12_11 : below (2,2) (2,1) := h.2.2.2.1 (.inr (2,1))
  have e11_10 : below (2,1) (2,0) := h.2.2.2.1 (.inr (2,0))
  have e12_13 : below (2,2) (2,3) := h.2.2.2.1 (.inr (2,2))
  have e14_9 : below (2,4) (1,4) := h.2.2.2.1 (.inl (1,4))
  have e9_8 : below (1,4) (1,3) := h.2.2.2.1 (.inr (1,3))
  have e0_8 : below (0,0) (1,3) := by
    rcases h.2.2.1 (0,0) (1,3) (by decide) with good | e8_0
    · exact good
    · exact (h.2.2.2.2 (.inr (0,0)) (.inr (1,2)) rfl (Or.inr ⟨e8_0, (tr e0_5 (tr e5_6 e6_7)), (tr e7_2 e2_1)⟩)).elim
  have e5_8 : below (1,0) (1,3) := by
    rcases h.2.2.1 (1,0) (1,3) (by decide) with good | e8_5
    · exact good
    · exact (h.2.2.2.2 (.inl (0,0)) (.inl (0,3)) rfl (Or.inl ⟨e0_8, e8_5, (tr e5_6 (tr e6_7 (tr e7_2 e2_3)))⟩)).elim
  have e13_10 : below (2,3) (2,0) := by
    rcases h.2.2.1 (2,3) (2,0) (by decide) with good | e10_13
    · exact good
    · exact (h.2.2.2.2 (.inl (1,0)) (.inl (1,3)) rfl (Or.inl ⟨e5_8, (tr e8_7 (tr e7_12 (tr e12_11 e11_10))), e10_13⟩)).elim
  have e13_11 : below (2,3) (2,1) := by
    rcases h.2.2.1 (2,3) (2,1) (by decide) with good | e11_13
    · exact good
    · exact (h.2.2.2.2 (.inr (2,0)) (.inr (2,2)) rfl (Or.inr ⟨e12_11, e11_13, e13_10⟩)).elim
  exact h.2.2.2.2 (.inr (2,1)) (.inr (2,3)) rfl (Or.inr ⟨(tr e14_9 (tr e9_8 (tr e8_7 e7_12))),e12_13,e13_11⟩)

def rows : Array Nat := #[12742,260,256,260,133420,133376,12678,262,0,261631,133566,131328,8582,390,8590,224702,134590,256]
def known (i j : Fin 18) := rows[i.val]!.testBit j.val
private def witnesses : Array (Array (Array Nat)) := #[#[#[9,14,16,15,5,6,10,13,17,0,4,7,11,12,2,1,3,8],#[5,10,13,12,11,14,6,9,17,0,4,15,7,8,2,1,3,16],#[1,14,16,15,9,10,2,13,17,0,8,11,3,6,5,4,7,12],#[10,15,16,9,5,6,11,14,17,0,4,7,12,13,2,1,3,8],#[9,14,16,15,4,5,10,13,17,0,3,6,11,12,8,1,2,7],#[9,14,16,15,4,5,10,13,17,0,3,6,11,12,8,1,2,7]],#[#[4,15,16,10,9,11,5,14,17,0,3,12,6,8,7,1,2,13],#[8,15,16,13,4,5,9,14,17,0,3,6,10,12,11,1,2,7],#[4,10,13,12,11,14,5,9,17,0,3,15,6,8,7,1,2,16],#[1,15,16,10,9,11,2,14,17,0,8,12,3,6,5,4,7,13],#[7,15,16,6,5,11,8,14,17,0,3,12,9,10,4,1,2,13],#[7,15,16,6,5,11,8,14,17,0,3,12,9,10,4,1,2,13]],#[#[7,14,16,6,4,10,8,13,17,0,3,11,9,12,5,1,2,15],#[2,10,16,12,11,13,3,9,17,0,8,14,4,6,5,1,7,15],#[10,15,16,9,4,5,11,14,17,0,3,6,12,13,8,1,2,7],#[7,12,13,6,4,14,8,11,17,0,3,15,9,10,5,1,2,16],#[1,14,16,9,7,10,2,13,17,0,6,11,3,12,8,4,5,15],#[1,14,16,9,7,10,2,13,17,0,6,11,3,12,8,4,5,15]],#[#[5,14,16,15,4,6,7,13,17,0,3,9,8,12,11,1,2,10],#[2,11,16,12,10,13,3,9,17,0,8,14,4,6,5,1,7,15],#[10,15,16,9,4,5,11,14,17,0,3,6,12,13,8,1,2,7],#[4,11,13,12,7,14,5,10,17,0,3,15,6,9,8,1,2,16],#[1,14,16,15,7,8,2,13,17,0,6,9,3,12,11,4,5,10],#[2,10,16,12,11,13,3,9,17,0,6,14,4,8,7,1,5,15]]]

private def sortedBy (r : Array Nat) : Bool :=
  (List.range 18).all fun i => (List.range 18).all fun j =>
    !(rows[i]!.testBit j) || r[i]! < r[j]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem validTables : ∀ (p : Fin 4) (k : Fin 6),
    let r := witnesses[p.val]![k.val]!
    accepts propagationObstruction (fun q => q == p.val) r = true ∧ sortedBy r = true := by decide

private def supports (p : Fin 4) (i j : Fin 18) : Bool :=
  (List.finRange 6).any fun k => witnesses[p.val]![k.val]![i.val]! < witnesses[p.val]![k.val]![j.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem orientationTables : (List.finRange 4).all (fun p =>
    (List.finRange 18).all (fun i => (List.finRange 18).all fun j =>
      i == j || known j i || supports p i j)) = true := by decide

theorem binary_support_without_fold :
    (¬ ∃ below, ValidStack propagationObstruction below) ∧
    ∀ (p : Fin 4) (i j : Fin 18), i ≠ j → known j i = false →
      ∃ r : Array Nat, accepts propagationObstruction (fun q => q == p.val) r = true ∧
        sortedBy r = true ∧ r[i.val]! < r[j.val]! := by
  refine ⟨propagationObstruction_no_stack, ?_⟩
  intro p i j ne missing
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp orientationTables p
    (List.mem_ofFn.mpr ⟨p,rfl⟩)) i (List.mem_ofFn.mpr ⟨i,rfl⟩)) j (List.mem_ofFn.mpr ⟨j,rfl⟩)
  simp [ne,missing] at h
  obtain ⟨k,_,lt⟩ := List.any_eq_true.mp h
  exact ⟨_,(validTables p k).1,(validTables p k).2,of_decide_eq_true lt⟩

end MapFolding.PageSupport
