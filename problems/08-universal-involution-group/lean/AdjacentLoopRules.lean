import CayleyRelators
import RankThreeUpper

namespace UniversalInvolutionGroup.AdjacentLoopRules

open CayleyPaths CayleyRelators

/-- Available square-one substitutions when mark 0 commutes with marks 1 and 2. -/
inductive Letter where
  | mark (i : Fin 4)
  | tx
  | tz

def Letter.word : Letter → List (Fin 4)
  | .mark i => [i]
  | .tx => [0, 1]
  | .tz => [0, 2]

def expand (letters : Fin 3 → Letter) (word : List (Fin 3)) : List (Fin 4) :=
  word.flatMap (fun i => (letters i).word)

theorem commLoop (M : Model 4 A) (h : Fin 4)
    (hc : M.groupLaws.Commutes (M.gen 0) (M.gen h)) :
    walk M M.one [0, h, 0, h] = M.one := by
  have hs := M.groupLaws.square_mul_of_commutes hc
  change square M.mul (M.mul (M.gen 0) (M.gen h)) =
    M.mul (square M.mul (M.gen 0)) (square M.mul (M.gen h)) at hs
  change value M ([0, h] ++ [0, h]) = M.one
  rw [value_append]
  simp only [value, walk, step, M.oneMul]
  change square M.mul (M.mul (M.gen 0) (M.gen h)) = M.one
  rw [hs, M.genSq, M.genSq, M.oneMul]

private theorem letter_square (M : Model 4 A)
    (htx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (htz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) (letter : Letter) :
    square M.mul (value M letter.word) = M.one := by
  cases letter with
  | mark i => simpa only [Letter.word, value, walk, step, M.oneMul] using M.genSq i
  | tx => simpa only [Letter.word, value_append, square] using
      (show value M ([0, 1] ++ [0, 1]) = M.one from commLoop M 1 htx)
  | tz => simpa only [Letter.word, value_append, square] using
      (show value M ([0, 2] ++ [0, 2]) = M.one from commLoop M 2 htz)

private theorem walk_expanded (M : Model 4 A) (letters : Fin 3 → Letter)
    (hs : ∀ i, square M.mul (value M (letters i).word) = M.one)
    (start : A) (word : List (Fin 3)) :
    walk (M.rename (fun i => value M (letters i).word) hs) start word =
      walk M start (expand letters word) := by
  induction word generalizing start with
  | nil => rfl
  | cons i rest ih =>
    change walk (M.rename (fun j => value M (letters j).word) hs)
      (M.mul start (value M (letters i).word)) rest =
      walk M start ((letters i).word ++ expand letters rest)
    rw [ih, walk_append]
    congr 1
    simpa only [M.mulOne, value] using (walk_mul M start M.one (letters i).word).symm

/-- Lift an equality in the rank-three table to an expanded identity loop. -/
theorem tripleLoop (M : Model 4 A)
    (htx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (htz : M.groupLaws.Commutes (M.gen 0) (M.gen 2))
    (letters : Fin 3 → Letter) (left right : List (Fin 3))
    (same : RankThreeUpper.follow 0 left = RankThreeUpper.follow 0 right) :
    walk M M.one (expand letters left ++ (expand letters right).reverse) = M.one := by
  let hs i := letter_square M htx htz (letters i)
  have eq := RankThreeUpper.word_eq (M.rename (fun i => value M (letters i).word) hs)
    left right same
  change walk (M.rename (fun i => value M (letters i).word) hs) M.one left =
    walk (M.rename (fun i => value M (letters i).word) hs) M.one right at eq
  rw [walk_expanded, walk_expanded] at eq
  rw [walk_append, eq, walk_reverse_cancel]

end UniversalInvolutionGroup.AdjacentLoopRules
