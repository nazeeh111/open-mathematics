import CayleyPaths
import Residual

namespace UniversalInvolutionGroup.CayleyRelators

open CayleyPaths

/-- Cancellation at the beginning of an unsigned word in involutive marks. -/
def push (i : Fin n) : List (Fin n) → List (Fin n)
  | [] => [i]
  | j :: tail => if i = j then tail else i :: j :: tail

/-- Free reduction of a word in involutive marks. -/
def red : List (Fin n) → List (Fin n)
  | [] => []
  | i :: tail => push i (red tail)

theorem walk_push (M : Model n A) (start : A) (i : Fin n) (word : List (Fin n)) :
    walk M start (push i word) = walk M start (i :: word) := by
  cases word with
  | nil => rfl
  | cons j tail =>
    by_cases he : i = j
    · subst j
      simp only [push, if_true, walk, step_step]
    · simp only [push, if_neg he]

theorem walk_red (M : Model n A) (start : A) (word : List (Fin n)) :
    walk M start (red word) = walk M start word := by
  induction word generalizing start with
  | nil => rfl
  | cons i tail ih =>
    rw [red, walk_push]
    exact ih (step M start i)

/-- The only computation required of a proposed free-word equality is a
comparison of its two reduced lists. -/
theorem walk_eq_of_red_eq (M : Model n A) (start : A) {words₁ words₂ : List (Fin n)}
    (h : red words₁ = red words₂) : walk M start words₁ = walk M start words₂ := by
  rw [← walk_red M start words₁, ← walk_red M start words₂, h]

theorem walk_append (M : Model n A) (start : A) (u v : List (Fin n)) :
    walk M start (u ++ v) = walk M (walk M start u) v := by
  induction u generalizing start with
  | nil => rfl
  | cons i tail ih => exact ih (step M start i)

theorem walk_reverse_cancel (M : Model n A) (start : A) (word : List (Fin n)) :
    walk M (walk M start word) word.reverse = start := by
  induction word generalizing start with
  | nil => rfl
  | cons i tail ih =>
    rw [walk, List.reverse_cons, walk_append, ih]
    exact step_step M start i

def value (M : Model n A) (word : List (Fin n)) : A :=
  walk M M.one word

theorem value_append (M : Model n A) (u v : List (Fin n)) :
    value M (u ++ v) = M.mul (value M u) (value M v) := by
  unfold value
  rw [walk_append]
  simpa only [M.mulOne] using walk_mul M (walk M M.one u) M.one v

theorem value_reverse (M : Model n A) (word : List (Fin n)) :
    value M word.reverse = M.inv (value M word) := by
  apply Eq.symm
  apply M.groupLaws.inverse_unique
  change M.mul (value M word) (value M word.reverse) = M.one
  rw [← value_append, value, walk_append, walk_reverse_cancel]

/-- A word certified square-one by the marked generators, conjugation, and
the commutator of two square-one inputs. -/
inductive Witness (n : Nat) where
  | mark (i : Fin n)
  | conj (child : Witness n) (byWord : List (Fin n))
  | comm (left right : Witness n)

def Witness.word : Witness n → List (Fin n)
  | .mark i => [i]
  | .conj child byWord => byWord.reverse ++ child.word ++ byWord
  | .comm left right =>
    let pair := left.word ++ right.word
    pair ++ pair

theorem Witness.square_one (M : Model n A) (w : Witness n) :
    square M.mul (value M w.word) = M.one := by
  induction w with
  | mark i =>
    simpa only [Witness.word, value, walk, step, M.oneMul] using M.genSq i
  | conj child byWord ih =>
    simp only [Witness.word, value_append, value_reverse, M.assoc]
    exact M.groupLaws.conj_square_one ih (value M byWord)
  | comm left right ihl ihr =>
    simpa only [Witness.word, value_append, fourth, square] using
      M.pair (value M left.word) (value M right.word) ihl ihr

/-- The shorter unsigned spelling of a witness commutator has the usual
group-commutator value. -/
theorem Witness.value_comm (M : Model n A) (left right : Witness n) :
    value M (Witness.comm left right).word =
      M.groupLaws.comm (value M left.word) (value M right.word) := by
  rw [M.groupLaws.comm_eq_square (left.square_one M) (right.square_one M)]
  simp only [Witness.word, value_append, square]
  rfl

/-- Initial relators furnished by the square-one and pair laws. -/
inductive Seed (n : Nat) where
  | square (witness : Witness n)
  | fourth (left right : Witness n)

def Seed.word : Seed n → List (Fin n)
  | .square witness => witness.word ++ witness.word
  | .fourth left right =>
    let pair := left.word ++ right.word
    let twice := pair ++ pair
    twice ++ twice

theorem Seed.value_eq_one (M : Model n A) (seed : Seed n) :
    value M seed.word = M.one := by
  cases seed with
  | square witness =>
    simpa only [Seed.word, value_append, UniversalInvolutionGroup.square] using witness.square_one M
  | fourth left right =>
    simpa only [Seed.word, value_append, UniversalInvolutionGroup.fourth, UniversalInvolutionGroup.square] using
      M.pair (value M left.word) (value M right.word)
        (left.square_one M) (right.square_one M)

/-- A relator can be read in either direction and conjugated by an arbitrary
unsigned word. Cyclic rotations are included up to free reduction. -/
def conjugated (seed : Seed n) (reverse : Bool) (byWord : List (Fin n)) :
    List (Fin n) :=
  byWord.reverse ++ (if reverse then seed.word.reverse else seed.word) ++ byWord

theorem value_conjugated (M : Model n A) (seed : Seed n) (reverse : Bool)
    (byWord : List (Fin n)) : value M (conjugated seed reverse byWord) = M.one := by
  have hs : walk M M.one seed.word = M.one := seed.value_eq_one M
  have hr : value M seed.word.reverse = M.one := by
    have hc := walk_reverse_cancel M M.one seed.word
    simpa only [value, hs] using hc
  have ho : value M (if reverse then seed.word.reverse else seed.word) = M.one := by
    cases reverse <;> simp only [Bool.false_eq_true, if_false, if_true, hr, seed.value_eq_one]
  simp only [conjugated, value_append, value_reverse M byWord, ho, M.oneMul, M.mulOne, M.invMul]

/-- Lift a concrete free reduction check to a relator loop at every vertex.
The equality argument is decidable for literal words. -/
theorem relator (M : Model n A) (start : A) (word : List (Fin n))
    (seed : Seed n) (reverse : Bool) (byWord : List (Fin n))
    (h : red word = red (conjugated seed reverse byWord)) : walk M start word = start :=
  (walk_eq_of_red_eq M start h).trans
    (loop_of_identity M (value_conjugated M seed reverse byWord) start)

end UniversalInvolutionGroup.CayleyRelators
