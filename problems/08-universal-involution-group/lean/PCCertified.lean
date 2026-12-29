import PCRank
import PCHeavy
import PCCoordinates

/-!
The two finite conditions used downstream. The equation check includes
some of the consistency checks. Looking up an entry by its purported
address is accepted only if its entire input triple agrees.
-/

namespace UniversalInvolutionGroup.PC.Certificate

theorem checkAt_spec {i : Nat} (h : checkAt i = true) :
    answer (query i) = some (expected i) := by
  exact beq_iff_eq.mp h

theorem present_pass (equations : PassRange checkAt 0 size) {i j k : Ix}
    (test : present i.val j.val k.val = true) : Pass delta i j k := by
  unfold present at test
  dsimp only at test
  rw [Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨lt,h⟩ := test
  have ok := checkAt_spec (equations _ (Nat.zero_le _) lt)
  split at h
  · rename_i a b c eqn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ex,ey⟩,ez⟩ := h
    rw [eqn,answer] at ok
    split at ok
    · rw [Fin.ext ex,Fin.ext ey,Fin.ext ez]
      exact ⟨_,ok⟩
    · cases ok
  · cases h

theorem light_checks (equations : PassRange checkAt 0 size)
    (cover : PassRange coverAt 0 224) : CoversOverlaps delta := by
  intro i j k ij jk ik h
  have a := (table_bounds i).1
  have b := (table_bounds j).1
  have bound : k.val < 224 := by
    have lt : ¬ 9 ≤ table.weight k := by omega
    have cut := (not_congr (table_cut k (by decide : 9 ≤ 20))).mpr lt
    exact Nat.lt_of_not_ge cut
  have hj := allBelow_spec (cover k.val (Nat.zero_le _) bound)
    (show j.val < k.val+1 from Nat.lt_succ_of_le jk)
  have clip : i.val < start (11-weight j.val-weight k.val) := by
    have hw := (not_congr (table_cut i (by omega : 11-table.weight j-table.weight k ≤ 20))).mpr
      (by omega)
    exact Nat.lt_of_not_ge hw
  have hi := allBelow_spec hj (Nat.lt_min.mpr ⟨Nat.lt_succ_of_le ij,clip⟩)
  simp only [covered,Bool.or_eq_true,beq_iff_eq] at hi
  rcases hi with (e|ok)|ok
  · exact (Nat.ne_of_lt ik e).elim
  · exact present_pass equations ok
  · exact Option.isSome_iff_exists.mp ok

theorem consistent (equations : PassRange checkAt 0 size)
    (cover : PassRange coverAt 0 224) :
    ∃ A : Type, Nonempty (Coordinates table A) :=
  coordinates_exist table_strict (stable_of_coverage (light_checks equations cover))

end UniversalInvolutionGroup.PC.Certificate
