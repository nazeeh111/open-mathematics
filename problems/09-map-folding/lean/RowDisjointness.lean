import MapFolding

namespace MapFolding.RowDisjointness

-- These two independently selected lists give the directions in each strip.
private def upper (bit : Bool) : List Nat :=
  if bit then [2, 1, 0, 6, 7, 8, 9, 3, 4, 10, 11, 5] else [0, 6, 7, 1, 2, 8, 9, 10, 11, 5, 4, 3]

private def lower (bit : Bool) : List Nat :=
  if bit then [0, 6, 7, 1, 2, 8, 9, 10, 11, 5, 4, 3] else [0, 6, 7, 1, 2, 8, 9, 3, 4, 10, 11, 5]


private def before (x y : Bool) (r c s d : Nat) : Bool :=
  if s < 2 then decide ((upper x).idxOf (6*r+c) < (upper x).idxOf (6*s+d))
  else decide ((lower y).idxOf (6*(2-r)+c) < (lower y).idxOf (6*(2-s)+d))

def block (x y : Bool) : Assignment 6 where
  horizontalMountain := fun (r,c) =>
    (before x y r c (r.val+1) c) == ((r.val+c.val)%2 == 0)
  verticalMountain := fun (r,c) =>
    (before x y r c r (c.val+1)) == ((r.val+c.val)%2 == 0)

private def witnessRank (ranks : Array (Fin 18)) (c : Cell 6) : Fin 18 :=
  ranks[6*c.1.val+c.2.val]!

private def rank00 := witnessRank #[0,5,6,17,16,15,2,3,8,9,12,13,1,4,7,10,11,14]
private def rank01 := witnessRank #[0,5,6,17,14,13,2,3,8,9,10,11,1,4,7,16,15,12]
private def rank10 := witnessRank #[2,1,0,11,12,17,4,5,8,9,14,15,3,6,7,10,13,16]

private theorem conflict : ¬ ∃ below, ValidStack (block true true) below := by
  rintro ⟨below, h⟩
  have tr := @h.2.1
  have e0 : below (0, 2) (0, 1) := h.2.2.2.1 (.inr (0, 1))
  have e1 : below (0, 1) (1, 1) := h.2.2.2.1 (.inl (0, 1))
  have e2 : below (1, 1) (2, 1) := h.2.2.2.1 (.inl (1, 1))
  have e3 : below (2, 1) (2, 2) := h.2.2.2.1 (.inr (2, 1))
  have e4 : below (2, 2) (1, 2) := h.2.2.2.1 (.inl (1, 2))
  have e5 : below (1, 2) (1, 3) := h.2.2.2.1 (.inr (1, 2))
  have e6 : below (1, 3) (0, 3) := h.2.2.2.1 (.inl (0, 3))
  have e7 : below (0, 3) (0, 4) := h.2.2.2.1 (.inr (0, 3))
  have e8 : below (0, 4) (1, 4) := h.2.2.2.1 (.inl (0, 4))
  have e9 : below (1, 4) (2, 4) := h.2.2.2.1 (.inl (1, 4))
  have e10 : below (2, 4) (2, 3) := h.2.2.2.1 (.inr (2, 3))
  apply h.2.2.2.2 (.inr (0,2)) (.inr (2,2)) rfl
  exact Or.inl ⟨(tr e0 (tr e1 (tr e2 e3))), (tr e4 (tr e5 e6)), (tr e7 (tr e8 (tr e9 e10)))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem block_folds (x y : Bool) :
    (∃ below, ValidStack (block x y) below) ↔ ¬ (x = true ∧ y = true) := by
  cases x <;> cases y
  · exact ⟨fun _ => by decide, fun _ => (exists_rank_iff_validStack _).mp ⟨rank00, by decide⟩⟩
  · exact ⟨fun _ => by decide, fun _ => (exists_rank_iff_validStack _).mp ⟨rank01, by decide⟩⟩
  · exact ⟨fun _ => by decide, fun _ => (exists_rank_iff_validStack _).mp ⟨rank10, by decide⟩⟩
  · exact ⟨fun yes => (conflict yes).elim, fun h => (h ⟨rfl,rfl⟩).elim⟩

end MapFolding.RowDisjointness
