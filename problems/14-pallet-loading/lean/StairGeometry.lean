import StairBlueprint

/-! Containment and separation of the staircase grids. A left grid
whose height overlaps a horizontal grid ends at its left edge.
At the right edge the width inequality leaves room for the next step. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
open AxisChange Fifteen

abbrev Index (d : ℕ) := Fin (d+1) ⊕ (Fin d ⊕ (Fin d ⊕ Unit))

def boxes (d g q e : ℕ) : Index d → Block :=
  Sum.elim (fun i => row d g q e i.val)
    (Sum.elim (fun i => left d g q e i.val)
      (Sum.elim (fun i => right d g q e i.val) (fun _ => final d g q e)))

variable {d g q e i j : ℕ}

theorem inside (p : Parameters d g q e) (fit : e≤q) (z : Index d) :
    (boxes d g q e z).right (short d g) (long d g)≤width d g ∧
    (boxes d g q e z).top (short d g) (long d g)≤board d g := by
  rcases z with i|i|i|z
  · have le : i.val≤d := Nat.lt_succ_iff.mp i.isLt
    exact ⟨(row_width p i.val).trans ((edgeR_mono _ _ _ _ le).trans (base_bound p fit)),
      (row_height d g q e i).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)⟩
  · exact ⟨(left_width d g q e i).trans_le ((next p i.val).trans
      ((edgeR_mono _ _ _ _ i.isLt.le).trans (base_bound p fit))),
      (left_height d g q e i).trans_le
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ i.isLt) _)⟩
  · exact ⟨(right_width i.isLt.le _ _ _).trans_le (base_bound p fit),
      (right_height d g q e i).trans_le
        ((Nat.mul_le_mul_right _ i.isLt).trans (Nat.le_add_right _ _))⟩
  · exact ⟨final_width p fit,final_height p⟩

private theorem flip {a b : ℕ} {U V : Block} (h : Apart a b U V) : Apart a b V U := by
  unfold Apart at *
  tauto

private theorem row_row (p : Parameters d g q e) (ne : i≠j) :
    Apart (short d g) (long d g) (row d g q e i) (row d g q e j) := by
  have step {x y : ℕ} (lt : x<y) :
      (row d g q e x).top (short d g) (long d g)≤(row d g q e y).y := by
    rw [row_height]
    have r := Nat.mul_le_mul_right (long d g) lt
    rw [Nat.succ_mul] at r
    exact (Nat.add_le_add_left (order p) _).trans r
  rcases lt_or_gt_of_ne ne with h|h
  · exact Or.inr (Or.inr (Or.inl (step h)))
  · exact Or.inr (Or.inr (Or.inr (step h)))

private theorem left_left (d g q e : ℕ) (ne : i≠j) :
    Apart (short d g) (long d g) (left d g q e i) (left d g q e j) := by
  unfold Apart
  rw [left_height,left_height]
  rcases lt_or_gt_of_ne ne with h|h
  · exact Or.inr (Or.inr (Or.inl (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)))
  · exact Or.inr (Or.inr (Or.inr (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)))

private theorem right_right (d g q e : ℕ) (ne : i≠j) :
    Apart (short d g) (long d g) (right d g q e i) (right d g q e j) := by
  unfold Apart
  rw [right_height,right_height]
  rcases lt_or_gt_of_ne ne with h|h
  · exact Or.inr (Or.inr (Or.inl (Nat.mul_le_mul_right _ h)))
  · exact Or.inr (Or.inr (Or.inr (Nat.mul_le_mul_right _ h)))

private theorem row_left (d g q e i j : ℕ) :
    Apart (short d g) (long d g) (row d g q e i) (left d g q e j) := by
  rcases le_or_gt i j with le|lt
  · exact Or.inr (Or.inr (Or.inl ((row_height d g q e i).trans_le
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _))))
  · refine Or.inr (Or.inl ?_)
    rw [left_width]
    change edge d g q e (j+1)≤if i=0 then 0 else edge d g q e i
    rw [if_neg (by omega : i≠0)]
    exact edge_mono _ _ _ _ lt

private theorem row_right (p : Parameters d g q e) (i j : ℕ) :
    Apart (short d g) (long d g) (row d g q e i) (right d g q e j) := by
  rcases le_or_gt i j with le|lt
  · exact Or.inl ((row_width p i).trans (edgeR_mono _ _ _ _ le))
  · exact Or.inr (Or.inr (Or.inr ((right_height d g q e j).trans_le (Nat.mul_le_mul_right _ lt))))

private theorem left_right (p : Parameters d g q e) (i j : ℕ) :
    Apart (short d g) (long d g) (left d g q e i) (right d g q e j) := by
  rcases le_or_gt i j with le|lt
  · exact Or.inl ((left_width d g q e i).trans_le ((next p i).trans (edgeR_mono _ _ _ _ le)))
  · exact Or.inr (Or.inr (Or.inr ((right_height d g q e j).trans_le
      ((Nat.mul_le_mul_right _ lt).trans (Nat.le_add_right _ _)))))

theorem separate (p : Parameters d g q e) (z w : Index d) (ne : z≠w) :
    Apart (short d g) (long d g) (boxes d g q e z) (boxes d g q e w) := by
  have lastH (i : Fin (d+1)) :
      Apart (short d g) (long d g) (row d g q e i.val) (final d g q e) :=
    Or.inl ((row_width p i.val).trans (edgeR_mono _ _ _ _ (Nat.lt_succ_iff.mp i.isLt)))
  have lastL (i : Fin d) :
      Apart (short d g) (long d g) (left d g q e i.val) (final d g q e) :=
    Or.inl ((left_width d g q e i).trans_le
      ((next p i.val).trans (edgeR_mono _ _ _ _ i.isLt.le)))
  have lastR (i : Fin d) :
      Apart (short d g) (long d g) (right d g q e i.val) (final d g q e) :=
    Or.inl (right_width i.isLt.le g q e).le
  rcases z with i|i|i|⟨⟩ <;> rcases w with j|j|j|⟨⟩
  · exact row_row (i:=i.val) (j:=j.val) p (fun h => ne (by rw [Fin.ext h]))
  · exact row_left d g q e i.val j.val
  · exact row_right p i.val j.val
  · exact lastH i
  · exact flip (row_left d g q e j.val i.val)
  · exact left_left (i:=i.val) (j:=j.val) d g q e (fun h => ne (by rw [Fin.ext h]))
  · exact left_right p i.val j.val
  · exact lastL i
  · exact flip (row_right p j.val i.val)
  · exact flip (left_right p j.val i.val)
  · exact right_right (i:=i.val) (j:=j.val) d g q e (fun h => ne (by rw [Fin.ext h]))
  · exact lastR i
  · exact flip (lastH j)
  · exact flip (lastL j)
  · exact flip (lastR j)
  · exact False.elim (ne rfl)

#print axioms inside
#print axioms separate
end PalletLoading.Support.Sampling.Profile.Stairs.Blueprint
