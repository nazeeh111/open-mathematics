import RankThreeKernelModel
import RankThreeUpper

namespace UniversalInvolutionGroup.RankThreeExact

open CayleyPaths CayleyTableUpper RankThreeUpper

def fromIndex (i : Fin 2048) : Universal 3 :=
  value (canonical 3) table i.val

def toIndex (x : Universal 3) : Fin 2048 :=
  lift RankThreeKernelModel.model x

private theorem lift_walk (M : Model 3 A) (x : Universal 3) (w : List (Fin 3)) :
    lift M (walk (canonical 3) x w) = walk M (lift M x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s tail ih =>
    change lift M (walk (canonical 3) (mul x (gen s)) tail) =
      walk M (M.mul (lift M x) (M.gen s)) tail
    rw [ih, (lift_preserves M).2.2.1, (lift_preserves M).2.1]

theorem index_from (i : Fin 2048) : toIndex (fromIndex i) = i := by
  change lift RankThreeKernelModel.model (walk (canonical 3) one (table.rep i.val)) = i
  rw [lift_walk]
  exact RankThreeKernelModel.representativeWalk i

theorem from_index (x : Universal 3) : fromIndex (toIndex x) = x := by
  have h := cover x
  obtain ⟨i, hi, he⟩ := List.mem_map.mp h
  let j : Fin 2048 := ⟨i,List.mem_range.mp hi⟩
  change fromIndex j = x at he
  rw [← he, index_from]

/-- A two-sided indexing proves the exact cardinality of the universal group. -/
theorem rank_three_exact :
    ∃ (encode : Universal 3 → Fin 2048) (decode : Fin 2048 → Universal 3),
      (∀ i, encode (decode i) = i) ∧ (∀ x, decode (encode x) = x) :=
  ⟨toIndex, fromIndex, index_from, from_index⟩

/-- The first three marks of the genuine four-mark group contain 2048 distinct elements. -/
theorem rank_three_in_four (i j : Fin 2048)
    (h : includePrefix 3 (fromIndex i) = includePrefix 3 (fromIndex j)) : i = j := by
  have eq := congrArg (eraseLast 3) h
  rw [erase_include, erase_include] at eq
  simpa only [index_from] using congrArg toIndex eq

end UniversalInvolutionGroup.RankThreeExact
