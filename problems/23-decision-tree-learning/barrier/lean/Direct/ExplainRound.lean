import Direct.ExplainBisect
import Direct.ExplainChange
import Direct.ExplainActive

/-! The randomized maximal monomial algorithm in expectation form. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Pick any bisection depth with room for the raw coordinates. -/
structure Depth (I : Type) [Fintype I] where
  bits : ℕ
  cover : Fintype.card I ≤ 2^bits

def pick (a : Depth I) (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J)
    (X Y : Finset I) (ne : diff p S Z X ≠ diff p S Z Y) : Move p S Z :=
  bisect p S Z a.bits univ X Y (by simpa using a.cover)
    (fun i h => (h (mem_univ i)).elim) ne

/-- The value of a continuation F in expectation after using up to k
more retained-point comparisons at the same mask Z. -/
def retain (a : Depth I) (p : Finset I → Finset J → K) (Z : Finset J)
    (F : Finset I → ℚ) : ℕ → Finset I → Finset I → ℚ
  | 0, S, _ => F S
  | k+1, S, X => mean fun Y =>
    if e : diff p S Z X = diff p S Z Y then F S else
      let v := pick a p S Z X Y e
      retain a p Z F k (insert v.i S) v.x

def pair (a : Depth I) (p : Finset I → Finset J → K) (Z : Finset J)
    (F : Finset I → ℚ) (d : ℕ) (S X Y : Finset I) : ℚ :=
  if e : diff p S Z X = diff p S Z Y then F S else
    let v := pick a p S Z X Y e
    retain a p Z F d (insert v.i S) v.x

def slice (a : Depth I) (p : Finset I → Finset J → K) (Z : Finset J)
    (F : Finset I → ℚ) (d : ℕ) (S : Finset I) :=
  mean (fun Y => mean (fun X => pair a p Z F d S X Y))

def round [Fintype J] (a : Depth I) (p : Finset I → Finset J → K)
    (F : Finset I → ℚ) (d : ℕ) (S : Finset I) :=
  mean fun Z => slice a p Z F d S

end Walk

end Direct.Explain
