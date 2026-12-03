import CayleyRelators
import RankThreeUpper

namespace UniversalInvolutionGroup.RankThreeMarkCorrection

open CayleyRelators

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Unsigned spelling of the commutator of two square-one words. -/
def bracketWord (x y : List (Fin 3)) : List (Fin 3) :=
  let pair := x ++ y
  pair ++ pair

def yWord : List (Fin 3) := bracketWord (bracketWord [0] [1]) [2]

def yPrimeWord : List (Fin 3) := bracketWord (bracketWord [0] [2]) [1]

def kWord : List (Fin 3) := yWord ++ yPrimeWord

def correctedWord : List (Fin 3) := 0 :: kWord

def replaceMark (i : Fin 3) : List (Fin 3) :=
  if i = 0 then correctedWord else if i = 1 then [2] else [1]

def transform (word : List (Fin 3)) : List (Fin 3) := word.flatMap replaceMark

theorem value_mark (M : Model n A) (i : Fin n) : value M [i] = M.gen i := by
  simp only [value, CayleyPaths.walk, CayleyPaths.step, M.oneMul]

theorem value_yWord (M : Model 3 A) :
    value M yWord = M.groupLaws.comm (M.groupLaws.comm (M.gen 0) (M.gen 1)) (M.gen 2) := by
  have h₁ := Witness.value_comm M (.mark 0) (.mark 1)
  have h₂ := Witness.value_comm M (.comm (.mark 0) (.mark 1)) (.mark 2)
  change value M (bracketWord [0] [1]) =
    M.groupLaws.comm (value M [0]) (value M [1]) at h₁
  change value M yWord =
    M.groupLaws.comm (value M (bracketWord [0] [1])) (value M [2]) at h₂
  simpa only [h₁, value_mark] using h₂

theorem value_yPrimeWord (M : Model 3 A) :
    value M yPrimeWord = M.groupLaws.comm (M.groupLaws.comm (M.gen 0) (M.gen 2)) (M.gen 1) := by
  have h₁ := Witness.value_comm M (.mark 0) (.mark 2)
  have h₂ := Witness.value_comm M (.comm (.mark 0) (.mark 2)) (.mark 1)
  change value M (bracketWord [0] [2]) =
    M.groupLaws.comm (value M [0]) (value M [2]) at h₁
  change value M yPrimeWord =
    M.groupLaws.comm (value M (bracketWord [0] [2])) (value M [1]) at h₂
  simpa only [h₁, value_mark] using h₂

theorem k_square_one (M : Model 3 A) :
    square M.mul (value M kWord) = M.one := by
  have h := RankThreeUpper.word_eq M (kWord ++ kWord) [] (by decide +kernel)
  change value M (kWord ++ kWord) = M.one at h
  simpa only [value_append, square] using h

theorem mark_commutes_k (M : Model 3 A) :
    M.groupLaws.Commutes (M.gen 0) (value M kWord) := by
  have h := RankThreeUpper.word_eq M ([0] ++ kWord) (kWord ++ [0]) (by decide +kernel)
  change value M ([0] ++ kWord) = value M (kWord ++ [0]) at h
  simpa only [value_append, value_mark, GroupLaws.Commutes, Model.groupLaws] using h

theorem y_commutes_k (M : Model 3 A) :
    M.groupLaws.Commutes (value M yWord) (value M kWord) := by
  have h := RankThreeUpper.word_eq M (yWord ++ kWord) (kWord ++ yWord) (by decide +kernel)
  change value M (yWord ++ kWord) = value M (kWord ++ yWord) at h
  simpa only [value_append, GroupLaws.Commutes, Model.groupLaws] using h

theorem corrected_square_one (M : Model 3 A) :
    square M.mul (value M correctedWord) = M.one := by
  have h := RankThreeUpper.word_eq M (correctedWord ++ correctedWord) [] (by decide +kernel)
  change value M (correctedWord ++ correctedWord) = M.one at h
  simpa only [value_append, square] using h

theorem transform_y (M : Model 3 A) :
    value M (transform yWord) = value M yPrimeWord :=
  RankThreeUpper.word_eq M (transform yWord) yPrimeWord (by decide +kernel)

theorem transform_y_prime (M : Model 3 A) :
    value M (transform yPrimeWord) = value M yWord :=
  RankThreeUpper.word_eq M (transform yPrimeWord) yWord (by decide +kernel)

theorem transform_k (M : Model 3 A) : value M (transform kWord) = value M kWord :=
  RankThreeUpper.word_eq M (transform kWord) kWord (by decide +kernel)

theorem transform_corrected (M : Model 3 A) :
    value M (transform correctedWord) = M.gen 0 :=
  (RankThreeUpper.word_eq M (transform correctedWord) [0] (by decide +kernel)).trans
    (value_mark M 0)

private def markedImages (i : Fin 4) : Universal 4 :=
  if i = 0 then value (inclusionModel 3) correctedWord
  else if i = 1 then gen 2
  else if i = 2 then gen 1
  else gen 3

private def correctedModel : Model 4 (Universal 4) :=
  (canonical 4).rename markedImages (by
    intro i
    unfold markedImages
    split
    · exact corrected_square_one (inclusionModel 3)
    · split
      · exact (canonical 4).genSq 2
      · split
        · exact (canonical 4).genSq 1
        · exact (canonical 4).genSq 3)

/-- Endomorphism with marked images (ak,c,b,d). -/
def correctedSwap : Universal 4 → Universal 4 := lift correctedModel

theorem correctedSwap_gen (i : Fin 4) :
    correctedSwap (gen i) =
      if i = 0 then value (inclusionModel 3) correctedWord
      else if i = 1 then gen 2
      else if i = 2 then gen 1
      else gen 3 := rfl

theorem correctedSwap_one : correctedSwap one = one := rfl

theorem correctedSwap_mul (x y : Universal 4) :
    correctedSwap (mul x y) = mul (correctedSwap x) (correctedSwap y) :=
  (lift_preserves correctedModel).2.2.1 x y

theorem correctedSwap_inv (x : Universal 4) :
    correctedSwap (inv x) = inv (correctedSwap x) :=
  (lift_preserves correctedModel).2.2.2 x

theorem correctedSwap_value (word : List (Fin 3)) :
    correctedSwap (value (inclusionModel 3) word) =
      value (inclusionModel 3) (transform word) := by
  have hm (i : Fin 3) :
      correctedSwap (gen i.castSucc) = value (inclusionModel 3) (replaceMark i) := by
    have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases hi i with h | h | h <;> subst i <;>
      simp [correctedSwap_gen, replaceMark, value_mark, inclusionModel, Model.rename]
  induction word with
  | nil => rfl
  | cons i tail ih =>
    change correctedSwap (value (inclusionModel 3) ([i] ++ tail)) =
      value (inclusionModel 3) (replaceMark i ++ transform tail)
    simp only [value_append, value_mark]
    change correctedSwap (mul (gen i.castSucc) (value (inclusionModel 3) tail)) =
      mul (value (inclusionModel 3) (replaceMark i)) (value (inclusionModel 3) (transform tail))
    rw [correctedSwap_mul, hm, ih]

/-- The corrected marking interchange is its own inverse. -/
theorem correctedSwap_involutive (x : Universal 4) : correctedSwap (correctedSwap x) = x := by
  have hgen (i : Fin 4) : correctedSwap (correctedSwap (gen i)) = gen i := by
    have hi : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases hi i with h | h | h | h <;> subst i
    · have ha : correctedSwap (gen 0) = value (inclusionModel 3) correctedWord := by
        simp [correctedSwap_gen]
      rw [ha, correctedSwap_value]
      exact transform_corrected (inclusionModel 3)
    · simp [correctedSwap_gen]
    · simp [correctedSwap_gen]
    · simp [correctedSwap_gen]
  have hh : Preserves (canonical 4) (fun y => correctedSwap (correctedSwap y)) := by
    refine ⟨rfl, hgen, ?_, ?_⟩
    · intro a b
      change correctedSwap (correctedSwap (mul a b)) =
        mul (correctedSwap (correctedSwap a)) (correctedSwap (correctedSwap b))
      simp only [correctedSwap_mul]
    · intro a
      change correctedSwap (correctedSwap (inv a)) = inv (correctedSwap (correctedSwap a))
      simp only [correctedSwap_inv]
  have hid : Preserves (canonical 4) id :=
    ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  exact congrFun ((unique_lift (canonical 4) _ hh).trans
    (unique_lift (canonical 4) _ hid).symm) x

end UniversalInvolutionGroup.RankThreeMarkCorrection
