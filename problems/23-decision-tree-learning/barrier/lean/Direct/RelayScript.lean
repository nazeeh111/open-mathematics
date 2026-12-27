import Direct.PilotFront

/-! Sequential replies to upper questions preserve the path and control errors. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type}

/-- Complete chronological transcript of an ordinary reference path. -/
def transcript : Test I → (I → Bool) → List I
  | .stop _, _ => []
  | .ask i _ u, x => i :: transcript (u (x i)) x

def answers (b : I → Bool) (t : Test I) (x : I → Bool) :=
  ((transcript t x).filter b).map x

/-- The two masks b,C specify upper requests and charged controls.
The ordinary replies on all other positions come from y. -/
def play (b C : I → Bool) : Test I → (I → Bool) → List Bool → List I × Bool × ℕ
  | .stop v, _, _ => ([],v,0)
  | .ask i p u, y, a =>
      let v := if b i then a.headD false else y i
      let r := play b C (u v) y (if b i then a.tail else a)
      (i :: r.1,r.2.1,(if C i = true ∧ v ≠ p then 1 else 0)+r.2.2)

theorem script (b C : I → Bool) (t : Test I) (x y : I → Bool)
    (same : ∀ i, b i = false → x i = y i) (tail : List Bool) :
    play b C t y (answers b t x ++ tail) =
      (transcript t x,t.run x,t.toll C x) := by
  induction t with
  | stop v => simp [transcript,play,Test.run,Test.toll]
  | ask i p u ih =>
    cases e : b i with
    | true =>
      have a : answers b (.ask i p u) x = x i :: answers b (u (x i)) x := by
        simp [answers,transcript,e]
      rw [a,play,transcript,Test.run,Test.toll]
      simp only [e,↓reduceIte,List.cons_append,List.headD_cons,List.tail_cons,ih]
    | false =>
      have a : answers b (.ask i p u) x = answers b (u (x i)) x := by
        simp [answers,transcript,e]
      rw [a,play,transcript,Test.run,Test.toll]
      simp only [e,Bool.false_eq_true,↓reduceIte,← same i e,ih]

theorem record [DecidableEq I] (t : Test I) (x : I → Bool) :
    (transcript t x).toFinset = t.seen x := by
  induction t with
  | stop _ => simp [transcript,Test.seen]
  | ask i p u ih => simp [transcript,Test.seen,ih]

end Direct.Relay
