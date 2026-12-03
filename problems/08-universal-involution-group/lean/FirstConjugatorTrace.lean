import BalancedTrace

/-!
This certificate replays paths in the adjacent relative table. Each
inferred edge is justified by a commuting-mark loop or an exact
rank-three equality checked independently of the adjacent table.
-/

namespace UniversalInvolutionGroup.FirstConjugatorTrace
open TwistedPaths
open BalancedTrace (commWord eraseMark eraseSq erased)

def transportLeft : List (Fin 4) :=
  commWord [0] (commWord (commWord [1] [3]) [2])

def transportRight : List (Fin 4) :=
  commWord (commWord (commWord [0] [3]) [1]) [2]

def factorOne : List (Fin 4) := commWord (commWord (commWord [0] [3]) [2]) [1]

def factorTwo : List (Fin 4) := commWord (commWord [0] (commWord [1] [3])) [2]

def splitLeft : List (Fin 4) := commWord [0] (commWord (commWord [1] [2]) [3])

private theorem fixed (M : Model 4 A) (i : Fin 4) (h : i ≠ 0) :
    step M (eraseMark M) M.one i = M.one := by
  simp only [step, eraseMark, if_neg h, M.oneMul, M.invMul, M.mulOne]

private theorem erasedComm (M : Model 4 A) (h : Fin 4) (nz : h ≠ 0) :
    (erased M).groupLaws.Commutes ((erased M).gen 0) ((erased M).gen h) := by
  change M.mul (eraseMark M 0) (eraseMark M h) = M.mul (eraseMark M h) (eraseMark M 0)
  simp [eraseMark, nz, M.oneMul, M.mulOne]


private def q0 (M : Model 4 A) := walk M (eraseMark M) M.one []
private def q1 (M : Model 4 A) := walk M (eraseMark M) M.one [0]
private def q2 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3]
private def q3 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0]
private def q4 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1]
private def q5 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2]
private def q6 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1]
private def q7 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2]
private def q8 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2]
private def q9 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3]
private def q10 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1]
private def q11 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3]
private def q12 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2]
private def q13 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1]
private def q14 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1]
private def q15 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3]
private def q16 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0]
private def q17 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2]
private def q18 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,2]
private def q19 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,3]
private def q20 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0]
private def q21 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1]
private def q22 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,1]
private def q23 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3]
private def q24 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,2]
private def q25 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3]
private def q26 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,2]
private def q27 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3]
private def q28 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,0]
private def q29 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,1]
private def q30 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,2]
private def q31 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0,2]
private def q32 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3]
private def q33 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,2,3]
private def q34 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,3,0]
private def q35 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0,1]
private def q36 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3]
private def q37 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,1,2]
private def q38 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0]
private def q39 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,1]
private def q40 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,2]
private def q41 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3,0]
private def q42 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3,1]
private def q44 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,2,3]
private def q45 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3,0]
private def q46 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3,1]
private def q47 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,0,1]
private def q48 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,0,2]
private def q49 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,0,3]
private def q50 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,1,3]
private def q51 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,2,3]
private def q52 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0,2,3]
private def q53 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,0]
private def q54 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,1]
private def q55 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,2,3,0]
private def q56 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,2,3,2]
private def q58 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0,1,3]
private def q59 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,0]
private def q60 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,2]
private def q61 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,1]
private def q62 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,2]
private def q63 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3]
private def q65 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,2,1]
private def q66 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3,0,1]
private def q67 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3,0,2]
private def q69 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,2,3,0]
private def q70 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3,0,1]
private def q71 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3,1,3]
private def q72 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,0,3,1]
private def q73 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,0,3,2]
private def q74 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,1,3,0]
private def q75 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,1,3,2]
private def q76 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,2,3,0]
private def q77 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0,2,3,0]
private def q78 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0,2,3,2]
private def q79 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,0,1]
private def q80 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,0,3]
private def q81 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,1,3]
private def q82 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,2,3,0,2]
private def q83 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,0]
private def q84 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,1]
private def q85 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,0,2]
private def q86 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,0,3]
private def q87 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,2,3]
private def q89 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,1,3]
private def q90 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,2,1]
private def q91 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,2,3]
private def q92 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3,1]
private def q93 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3,2]
private def q94 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3,0,1,3]
private def q95 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3,0,2,3]
private def q96 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3,0,1,3]
private def q97 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3,1,3,0]
private def q98 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,3,1,3,0,2]
private def q99 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0,2,3,0,3]
private def q100 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,0,1,3]
private def q101 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,0,3,2]
private def q102 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,1,3,0]
private def q103 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,1,2,3,0,2,3]
private def q104 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,0,3]
private def q105 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,0,2,3]
private def q106 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,2,3,0]
private def q108 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,1,3,0]
private def q109 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,1,3,1]
private def q111 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3,1,3]
private def q112 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3,2,3]
private def q113 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,2,1,3,0,2,3,0]
private def q115 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,2,1,3,1,3,0,3]
private def q117 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0,2,3,0,3,1]
private def q118 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,2,3,1,3,0,3]
private def q119 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,0,3,2]
private def q120 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,1,3,2,3,0,3]
private def q122 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,1,3,1,3]
private def q124 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3,1,3,0]
private def q126 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,1,3,0,2,3,0,3,1,3]
private def q127 (M : Model 4 A) := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,0,3,2,3]
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h1 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q0 M) 1 = (q0 M) := fixed M 1 (by decide)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h2 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q0 M) 2 = (q0 M) := fixed M 2 (by decide)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h3 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q0 M) 3 = (q0 M) := fixed M 3 (by decide)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h0 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q0 M) 0 = (q1 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h7 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q1 M) 3 = (q2 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h8 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q2 M) 0 = (q3 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h9 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q2 M) 1 = (q4 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h10 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q2 M) 2 = (q5 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h13 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q3 M) 1 = (q6 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h14 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q3 M) 2 = (q7 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h18 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q4 M) 2 = (q8 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h19 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q4 M) 3 = (q9 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h21 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q5 M) 1 = (q10 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h23 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q5 M) 3 = (q11 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h26 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q6 M) 2 = (q12 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h29 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q7 M) 1 = (q13 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h33 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q8 M) 1 = (q14 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h35 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q8 M) 3 = (q15 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h36 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q9 M) 0 = (q16 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h38 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q9 M) 2 = (q17 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h42 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q10 M) 2 = (q18 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h43 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q10 M) 3 = (q19 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h44 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q11 M) 0 = (q20 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h45 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q11 M) 1 = (q21 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h49 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q12 M) 1 = (q22 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h51 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q12 M) 3 = (q23 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h54 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q13 M) 2 = (q24 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h55 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q13 M) 3 = (q25 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h58 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q14 M) 2 = (q26 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h59 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q14 M) 3 = (q27 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h60 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q15 M) 0 = (q28 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h61 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q15 M) 1 = (q29 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h62 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q15 M) 2 = (q30 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h66 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q16 M) 2 = (q31 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h71 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q17 M) 3 = (q32 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h75 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q18 M) 3 = (q33 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h76 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q19 M) 0 = (q34 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h81 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q20 M) 1 = (q35 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h87 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q21 M) 3 = (q36 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h90 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q22 M) 2 = (q37 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h92 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q23 M) 0 = (q38 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h93 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q23 M) 1 = (q39 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h94 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q23 M) 2 = (q40 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h100 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q25 M) 0 = (q41 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h101 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q25 M) 1 = (q42 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h107 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q26 M) 3 = (q44 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h108 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q27 M) 0 = (q45 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h109 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q27 M) 1 = (q46 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h113 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q28 M) 1 = (q47 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h114 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q28 M) 2 = (q48 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h115 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q28 M) 3 = (q49 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h119 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q29 M) 3 = (q50 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h123 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q30 M) 3 = (q51 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h127 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q31 M) 3 = (q52 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h128 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q32 M) 0 = (q53 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h129 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q32 M) 1 = (q54 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h132 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q33 M) 0 = (q55 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h134 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q33 M) 2 = (q56 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h143 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q35 M) 3 = (q58 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h144 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q36 M) 0 = (q59 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h146 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q36 M) 2 = (q60 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h153 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q38 M) 1 = (q61 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h154 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q38 M) 2 = (q62 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h155 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q38 M) 3 = (q63 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h161 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q40 M) 1 = (q65 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h165 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q41 M) 1 = (q66 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h166 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q41 M) 2 = (q67 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h176 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q44 M) 0 = (q69 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h181 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q45 M) 1 = (q70 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h187 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q46 M) 3 = (q71 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h197 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q49 M) 1 = (q72 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h198 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q49 M) 2 = (q73 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h200 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q50 M) 0 = (q74 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h202 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q50 M) 2 = (q75 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h204 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q51 M) 0 = (q76 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h208 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q52 M) 0 = (q77 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h210 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q52 M) 2 = (q78 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h213 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q53 M) 1 = (q79 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h215 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q53 M) 3 = (q80 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h219 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q54 M) 3 = (q81 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h222 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q55 M) 2 = (q82 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h232 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q58 M) 0 = (q83 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h233 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q58 M) 1 = (q84 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h238 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q59 M) 2 = (q85 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h239 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q59 M) 3 = (q86 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h243 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q60 M) 3 = (q87 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h247 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q61 M) 3 = (q89 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h249 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q62 M) 1 = (q90 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h251 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q62 M) 3 = (q91 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h253 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q63 M) 1 = (q92 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h254 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q63 M) 2 = (q93 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h267 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q66 M) 3 = (q94 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h271 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q67 M) 3 = (q95 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h283 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q70 M) 3 = (q96 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h284 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q71 M) 0 = (q97 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h298 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q74 M) 2 = (q98 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h311 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q77 M) 3 = (q99 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h319 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q79 M) 3 = (q100 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h322 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q80 M) 2 = (q101 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h324 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q81 M) 0 = (q102 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h331 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q82 M) 3 = (q103 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h335 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q83 M) 3 = (q104 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h343 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q85 M) 3 = (q105 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h348 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q87 M) 0 = (q106 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h356 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q89 M) 0 = (q108 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h357 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q89 M) 1 = (q109 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h371 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q92 M) 3 = (q111 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h375 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q93 M) 3 = (q112 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h380 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q95 M) 0 = (q113 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h391 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q97 M) 3 = (q115 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h397 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q99 M) 1 = (q117 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h411 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q102 M) 3 = (q118 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h418 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q104 M) 2 = (q119 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h427 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q106 M) 3 = (q120 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h439 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q109 M) 3 = (q122 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h444 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q111 M) 0 = (q124 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h471 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q117 M) 3 = (q126 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h479 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q119 M) 3 = (q127 M) := rfl
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h5 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q1 M) 1 = (q1 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0]) (post := [0,1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q0 M)
  · exact (.cons (h0 M hx hz) .nil)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h1 M hx hz) .nil))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h16 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q6 M) 0 = (q4 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q2 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q2 M)
  · exact (.cons (h8 M hx hz) (.cons (h13 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h84 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q35 M) 0 = (q21 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q11 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q11 M)
  · exact (.cons (h44 M hx hz) (.cons (h81 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h45 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h116 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q47 M) 0 = (q29 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q15 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q15 M)
  · exact (.cons (h60 M hx hz) (.cons (h113 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h61 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h156 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q61 M) 0 = (q39 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q23 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q23 M)
  · exact (.cons (h92 M hx hz) (.cons (h153 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h93 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h168 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q66 M) 0 = (q42 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q25 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q25 M)
  · exact (.cons (h100 M hx hz) (.cons (h165 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h101 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h184 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q70 M) 0 = (q46 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q27 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q27 M)
  · exact (.cons (h108 M hx hz) (.cons (h181 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h109 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h216 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q79 M) 0 = (q54 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q32 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q32 M)
  · exact (.cons (h128 M hx hz) (.cons (h213 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h129 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h6 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q1 M) 2 = (q1 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0]) (post := [0,2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q0 M)
  · exact (.cons (h0 M hx hz) .nil)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h2 M hx hz) .nil))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h20 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q7 M) 0 = (q5 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q2 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q2 M)
  · exact (.cons (h8 M hx hz) (.cons (h14 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h32 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q12 M) 0 = (q8 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q4 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h68 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q31 M) 0 = (q17 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q9 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q9 M)
  · exact (.cons (h36 M hx hz) (.cons (h66 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h120 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q48 M) 0 = (q30 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q15 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q15 M)
  · exact (.cons (h60 M hx hz) (.cons (h114 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h62 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h160 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q62 M) 0 = (q40 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q23 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q23 M)
  · exact (.cons (h92 M hx hz) (.cons (h154 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h94 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h224 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q82 M) 0 = (q56 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q33 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q33 M)
  · exact (.cons (h132 M hx hz) (.cons (h222 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h134 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h240 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q85 M) 0 = (q60 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q36 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q36 M)
  · exact (.cons (h144 M hx hz) (.cons (h238 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h146 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h300 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q98 M) 0 = (q75 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q50 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q50 M)
  · exact (.cons (h200 M hx hz) (.cons (h298 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h202 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h40 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q13 M) 0 = (q10 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q5 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q5 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h29 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h21 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h56 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q22 M) 0 = (q14 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q8 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (h49 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h260 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q90 M) 0 = (q65 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q40 M)) (pre := [0,1]) (post := [1])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) (q40 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h160 M hx hz)) (.cons (h249 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h161 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h72 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q24 M) 0 = (q18 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q10 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q10 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h40 M hx hz)) (.cons (h54 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h42 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h104 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q37 M) 0 = (q26 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q14 M)) (pre := [0,2]) (post := [2])
  · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) (q14 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h56 M hx hz)) (.cons (h90 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h58 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h73 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q18 M) 1 = (q26 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q2 M)) (pre := [2,1,2]) (post := [2,1,2,1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 2
    have hword : RankThreeUpper.follow 0 [2,1,2,1] = RankThreeUpper.follow 0 [1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q2 M)
  · exact (.cons (h10 M hx hz) (.cons (h21 M hx hz) (.cons (h42 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h58 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) .nil))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h15 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q3 M) 3 = (q3 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,3,0]) (post := [0,3,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [0,2,0,2] = RankThreeUpper.follow 0 [2,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) .nil))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h65 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q16 M) 1 = (q16 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,3,1,3,0]) (post := [0,3,0,1,0,3,0,1,0,3,1,0,1,0,3,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [0,2,1,2,0,1] = RankThreeUpper.follow 0 [0,2,0,1,0,1,2,0,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) .nil))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h344 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q86 M) 0 = (q104 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q5 M)) (pre := [3,1,3,0,3]) (post := [3,0,3,0,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,1,2,0,2,0] = RankThreeUpper.follow 0 [2,1,0,2,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q5 M)
  · exact (.cons (h23 M hx hz) (.cons (h45 M hx hz) (.cons (h87 M hx hz) (.cons (h144 M hx hz) (.cons (h239 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h335 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h232 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h143 M hx hz)) (.cons (h84 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h45 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) .nil))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h196 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q49 M) 0 = (q63 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [3,0,3]) (post := [3,0,3,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,0,2,0] = RankThreeUpper.follow 0 [0,2,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (h115 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h155 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (h32 M hx hz) .nil))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h201 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q50 M) 1 = (q71 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [3,1,3]) (post := [3,1,3,1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,1,2,1] = RankThreeUpper.follow 0 [1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (h35 M hx hz) (.cons (h61 M hx hz) (.cons (h119 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h187 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h109 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) .nil))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h288 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q72 M) 0 = (q92 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [3,0,3,1]) (post := [1,3,1,0,1,3,1,0,1,3,1,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,0,2,1,0] = RankThreeUpper.follow 0 [2,0,1,0,1,2,1,0,1,2,1,0,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (h115 M hx hz) (.cons (h197 M hx hz) .nil))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h253 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h155 M hx hz)) (.cons (h153 M hx hz) (.cons (h156 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h93 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (h49 M hx hz) (.cons (h56 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (h35 M hx hz) (.cons (h61 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h116 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h113 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) .nil)))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h297 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q74 M) 1 = (q97 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [3,1,3,0]) (post := [0,3,0,1,0,3,0,1,0,3,1,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,1,2,0,1] = RankThreeUpper.follow 0 [2,0,1,0,1,2,0,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (h35 M hx hz) (.cons (h61 M hx hz) (.cons (h119 M hx hz) (.cons (h200 M hx hz) .nil))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h284 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h187 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h184 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h181 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h108 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h56 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h49 M hx hz)) (.cons (h32 M hx hz) (.cons (h35 M hx hz) (.cons (h61 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h116 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h113 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) .nil)))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h445 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q111 M) 1 = (q122 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [0,3,0,3,1,3]) (post := [3,1,3,1,0,3,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [0,2,0,2,1,2,1] = RankThreeUpper.follow 0 [0,2,0,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (h155 M hx hz) (.cons (h253 M hx hz) (.cons (h371 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h439 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h357 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h247 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h153 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (h32 M hx hz) .nil)))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h320 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q80 M) 0 = (q99 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q17 M)) (pre := [3,0,3]) (post := [3,0,3,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,0,2,0] = RankThreeUpper.follow 0 [0,2,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q17 M)
  · exact (.cons (h71 M hx hz) (.cons (h128 M hx hz) (.cons (h215 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h311 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h127 M hx hz)) (.cons (h68 M hx hz) .nil))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h292 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q93 M) 0 = (q73 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q49 M)) (pre := [0,2]) (post := [2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .tz
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q49 M)
  · exact (.cons (h196 M hx hz) (.cons (h254 M hx hz) .nil))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h198 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h82 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q20 M) 2 = (q20 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,3,2,3,0]) (post := [0,3,0,2,0,3,0,2,0,3,2,0,2,0,3,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [0,2,1,2,0,1] = RankThreeUpper.follow 0 [0,2,0,1,0,1,2,0,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (h23 M hx hz) (.cons (h44 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h44 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) .nil))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h130 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q32 M) 2 = (q51 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [3,2,3]) (post := [3,2,3,2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,1,2,1] = RankThreeUpper.follow 0 [1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (h71 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h123 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h62 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) .nil))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h214 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q53 M) 2 = (q76 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [3,2,3,0]) (post := [0,3,0,2,0,3,0,2,0,3,2,0,2,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,1,2,0,1] = RankThreeUpper.follow 0 [2,0,1,0,1,2,0,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (h71 M hx hz) (.cons (h128 M hx hz) .nil))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h204 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h123 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h120 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h114 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h68 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h66 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) .nil)))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h27 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q6 M) 3 = (q6 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,3,0,1]) (post := [1,0,3,1,0,3,1,0,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [0,1,2,1] = RankThreeUpper.follow 0 [0,2,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h13 M hx hz) .nil))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) .nil)))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h67 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q16 M) 3 = (q16 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,3,0,0,1,3,0]) (post := [0,3,1,0,0,3,0,1,0,0,3,0,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [0,1,0,2,1,0,1] = RankThreeUpper.follow 0 [2,0,1,0,2,0,1,0,2,1,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) .nil))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h333 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q83 M) 1 = (q94 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q5 M)) (pre := [3,0,1,3,0]) (post := [3,1,0,3,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [1,2,1,2] = RankThreeUpper.follow 0 [2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q5 M)
  · exact (.cons (h23 M hx hz) (.cons (h44 M hx hz) (.cons (h81 M hx hz) (.cons (h143 M hx hz) (.cons (h232 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h267 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h165 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h100 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h55 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h29 M hx hz)) (.cons (h20 M hx hz) .nil))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h336 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q94 M) 0 = (q84 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q5 M)) (pre := [0,1,3,0,1,3]) (post := [1,0,0,3,0,1,0,0,3,1,0,3,1,0,0,1,0,0,3,0,1,0,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,2,1,0] = RankThreeUpper.follow 0 [0,2,0,1,0,2,0,2,1,2,1,0,2,0,1,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q5 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h29 M hx hz) (.cons (h55 M hx hz) (.cons (h100 M hx hz) (.cons (h165 M hx hz) (.cons (h267 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h233 M hx hz)) (.cons (h232 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h232 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h143 M hx hz)) (.cons (h84 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h45 M hx hz)) (.cons (h44 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h44 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (h21 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h40 M hx hz)) (.cons (h55 M hx hz) (.cons (h101 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h168 M hx hz)) (.cons (h168 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h101 M hx hz)) (.cons (h100 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h100 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h55 M hx hz)) (.cons (h40 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h21 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h20 M hx hz) .nil)))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h385 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q108 M) 1 = (q96 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [0,3,0,1,3,0]) (post := [3,1,0,3,1,0,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [0,1,2,1,2] = RankThreeUpper.follow 0 [0,2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (h153 M hx hz) (.cons (h247 M hx hz) (.cons (h356 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h283 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h181 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h108 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (h32 M hx hz) .nil)))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h384 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q96 M) 0 = (q109 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [0,0,1,3,0,1,3]) (post := [1,0,0,3,0,1,0,0,3,1,0,3,1,0,0,1,0,0,3,0,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [0,2,1,2,1,0] = RankThreeUpper.follow 0 [2,0,1,0,2,0,2,1,2,1,0,2,0,1,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (h32 M hx hz) (.cons (h33 M hx hz) (.cons (h59 M hx hz) (.cons (h108 M hx hz) (.cons (h181 M hx hz) (.cons (h283 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h357 M hx hz)) (.cons (h356 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h356 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h247 M hx hz)) (.cons (h156 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h93 M hx hz)) (.cons (h92 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (h49 M hx hz) (.cons (h56 M hx hz) (.cons (h59 M hx hz) (.cons (h109 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h184 M hx hz)) (.cons (h184 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h109 M hx hz)) (.cons (h108 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h108 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h56 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h49 M hx hz)) (.cons (h32 M hx hz) .nil))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h461 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q124 M) 1 = (q115 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [3,0,3,0,1,3,0]) (post := [3,1,0,3,1,0,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [1,0,1,2,1,2] = RankThreeUpper.follow 0 [1,0,2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (h115 M hx hz) (.cons (h196 M hx hz) (.cons (h253 M hx hz) (.cons (h371 M hx hz) (.cons (h444 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h391 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h297 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h200 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h119 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h61 M hx hz)) (.cons (h60 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) .nil))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h460 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q115 M) 0 = (q122 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q8 M)) (pre := [3,0,0,1,3,0,1,3]) (post := [1,0,0,3,0,1,0,0,3,1,0,3,1,0,0,1,0,0,3,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [1,0,2,1,2,1,0] = RankThreeUpper.follow 0 [1,2,0,1,0,2,0,2,1,2,1,0,2,0,1,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q8 M)
  · exact (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (h61 M hx hz) (.cons (h119 M hx hz) (.cons (h200 M hx hz) (.cons (h297 M hx hz) (.cons (h391 M hx hz) .nil))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h445 M hx hz)) (.cons (h444 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h444 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h371 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h288 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h197 M hx hz)) (.cons (h196 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h196 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h115 M hx hz)) (.cons (h113 M hx hz) (.cons (h116 M hx hz) (.cons (h119 M hx hz) (.cons (h201 M hx hz) (.cons (h284 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h284 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h201 M hx hz)) (.cons (h200 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h200 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h119 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h116 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h113 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) .nil)))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h31 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q7 M) 3 = (q7 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,3,0,2]) (post := [2,0,3,2,0,3,2,0,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [0,1,2,1] = RankThreeUpper.follow 0 [0,2,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h14 M hx hz) .nil))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) .nil)))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h83 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q20 M) 3 = (q20 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,3,0,0,2,3,0]) (post := [0,3,2,0,0,3,0,2,0,0,3,0,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [0,1,0,2,1,0,1] = RankThreeUpper.follow 0 [2,0,1,0,2,0,1,0,2,1,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h10 M hx hz) (.cons (h23 M hx hz) (.cons (h44 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h44 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (h8 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) .nil))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h310 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q77 M) 2 = (q91 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [3,0,2,3,0]) (post := [3,2,0,3,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,2,1,2] = RankThreeUpper.follow 0 [2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h66 M hx hz) (.cons (h127 M hx hz) (.cons (h208 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h251 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h154 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) .nil))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h195 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q48 M) 3 = (q48 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [0,0,2,3,0,2]) (post := [2,0,3,2,0,3,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [0,2,1,2,1] = RankThreeUpper.follow 0 [0,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h16 M hx hz) (.cons (h18 M hx hz) (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (h114 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h114 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h27 M hx hz) (.cons (h16 M hx hz) .nil)))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h163 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q40 M) 3 = (q40 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [0,2,3,0,0,2]) (post := [2,0,3,2,0,0,2,0,3,2,0,3,2,0,0,3,2,0,3,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,2,1] = RankThreeUpper.follow 0 [1,0,1,2,1,0,2,1,2,1,2,0,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (h94 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h94 M hx hz)) (.cons (h92 M hx hz) (.cons (h155 M hx hz) (.cons (h254 M hx hz) (.cons (h292 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h292 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h254 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h196 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h115 M hx hz)) (.cons (h114 M hx hz) (.cons (h120 M hx hz) (.cons (h123 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h130 M hx hz)) (.cons (h128 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h128 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h67 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) .nil)))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h312 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q91 M) 0 = (q78 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [0,2,3,0,2,3]) (post := [2,0,3,0,3,2,0,0,2,0,3,2,0,3,0,3,2,0,0,2,0,3,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,2,1,0] = RankThreeUpper.follow 0 [0,1,2,0,2,1,0,1,2,1,2,0,2,1,0,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (h154 M hx hz) (.cons (h251 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h210 M hx hz)) (.cons (h208 M hx hz) (.cons (h311 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h320 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h215 M hx hz)) (.cons (h214 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h204 M hx hz)) (.cons (h204 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h214 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h128 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h67 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (h18 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (h32 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h27 M hx hz) (.cons (h16 M hx hz) .nil)))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h307 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q76 M) 3 = (q76 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [3,0,0,2,3,0,2]) (post := [2,0,3,2,0,3,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,0,2,1,2,1] = RankThreeUpper.follow 0 [1,0,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (h38 M hx hz) (.cons (h71 M hx hz) (.cons (h128 M hx hz) (.cons (h214 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h214 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h128 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h67 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) .nil))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h315 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q78 M) 3 = (q78 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [3,0,2,3,0,0,2]) (post := [2,0,3,0,3,2,0,3,2,0,0,3,2,0,3,2,0,0,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,2,1,0,2,1] = RankThreeUpper.follow 0 [2,0,2,1,2,1,0,2,1,2,1,0,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h66 M hx hz) (.cons (h127 M hx hz) (.cons (h208 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (h210 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h210 M hx hz)) (.cons (h208 M hx hz) (.cons (h311 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h320 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h215 M hx hz)) (.cons (h214 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h204 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h123 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h62 M hx hz)) (.cons (h60 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h27 M hx hz) (.cons (h26 M hx hz) (.cons (h32 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) .nil))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h404 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q101 M) 0 = (q112 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q4 M)) (pre := [3,0,2,3,0,3,0,2]) (post := [3,0,2,0,0,3,0,2,0,0,3,0,2,0,3,0,2,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,2,1,0,1,2,0] = RankThreeUpper.follow 0 [1,2,0,1,2,0,1,0,2,0,1,0,2,0,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q4 M)
  · exact (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h66 M hx hz) (.cons (h127 M hx hz) (.cons (h208 M hx hz) (.cons (h311 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h320 M hx hz)) (.cons (h322 M hx hz) .nil))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h375 M hx hz)) (.cons (h292 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h198 M hx hz)) (.cons (h196 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h196 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h115 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (h62 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h120 M hx hz)) (.cons (h120 M hx hz) (.cons (h123 M hx hz) (.cons (h204 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h214 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h128 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h68 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h66 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) .nil)))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h414 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q113 M) 2 = (q103 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q10 M)) (pre := [0,3,0,2,3,0]) (post := [3,2,0,3,2,0,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [0,1,2,1,2] = RankThreeUpper.follow 0 [0,2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q10 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h40 M hx hz)) (.cons (h55 M hx hz) (.cons (h100 M hx hz) (.cons (h166 M hx hz) (.cons (h271 M hx hz) (.cons (h380 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h331 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h222 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h132 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h75 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h42 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h40 M hx hz)) (.cons (h40 M hx hz) .nil)))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h186 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q46 M) 2 = (q46 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q1 M)) (pre := [3,1,2,1,3,1]) (post := [1,3,1,2,1,3,1,2,1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,0,1,0,2,0,1] = RankThreeUpper.follow 0 [0,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q1 M)
  · exact (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h18 M hx hz) (.cons (h33 M hx hz) (.cons (h59 M hx hz) (.cons (h109 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h109 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (h5 M hx hz) .nil)))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h225 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q56 M) 1 = (q56 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q1 M)) (pre := [3,2,1,2,3,2]) (post := [2,3,2,1,2,3,2,1,2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,1,0,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q1 M)
  · exact (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (h21 M hx hz) (.cons (h42 M hx hz) (.cons (h75 M hx hz) (.cons (h134 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h134 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h75 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h42 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h21 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) .nil)))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h326 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q81 M) 2 = (q81 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q1 M)) (pre := [3,1,3,2,3,1,3]) (post := [3,1,3,2,3,1,3,2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,0,2,1,2,0,2,1] = RankThreeUpper.follow 0 [1,2,0,2,1,2,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q1 M)
  · exact (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (h71 M hx hz) (.cons (h129 M hx hz) (.cons (h219 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h219 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h129 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) .nil))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h349 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q87 M) 1 = (q87 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q1 M)) (pre := [3,2,3,1,3,2,3]) (post := [3,2,3,1,3,2,3,1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [2,1,2,0,2,1,2,0] = RankThreeUpper.follow 0 [0,2,1,2,0,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q1 M)
  · exact (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (h23 M hx hz) (.cons (h45 M hx hz) (.cons (h87 M hx hz) (.cons (h146 M hx hz) (.cons (h243 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h243 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h146 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h87 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h45 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) .nil))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h263 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q65 M) 3 = (q65 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [1,2,3,2,1]) (post := [1,3,2,3,2,1,3,2,3,2,1,3,1,2,3,2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [0,1,2,1,0,2] = RankThreeUpper.follow 0 [1,2,1,0,2,0,1,2,1,2,0,1,2,1,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (h13 M hx hz) (.cons (h26 M hx hz) (.cons (h51 M hx hz) (.cons (h94 M hx hz) (.cons (h161 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h161 M hx hz)) (.cons (h163 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h94 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (h15 M hx hz) (.cons (h14 M hx hz) (.cons (h31 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (h13 M hx hz) (.cons (h27 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (h14 M hx hz) (.cons (h31 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) .nil))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h339 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q84 M) 3 = (q84 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q20 M)) (pre := [1,3,1]) (post := [1,3,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
    have hword : RankThreeUpper.follow 0 [0,2,0,2] = RankThreeUpper.follow 0 [2,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q20 M)
  · exact (.cons (h81 M hx hz) (.cons (h143 M hx hz) (.cons (h233 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h233 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h143 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h81 M hx hz)) (.cons (h83 M hx hz) .nil))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h329 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q82 M) 1 = (q82 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q55 M)) (pre := [2,0,1,0]) (post := [2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .tx
    have hword : RankThreeUpper.follow 0 [1,2,2] = RankThreeUpper.follow 0 [1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q55 M)
  · exact (.cons (h222 M hx hz) (.cons (h224 M hx hz) (.cons (h225 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h224 M hx hz)) .nil))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h222 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h425 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q106 M) 1 = (q106 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q106 M)) (pre := [0,1,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .tx
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q106 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h348 M hx hz)) (.cons (h349 M hx hz) (.cons (h348 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h282 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q70 M) 2 = (q70 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q45 M)) (pre := [1,0,2,0]) (post := [1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .tz
    have hword : RankThreeUpper.follow 0 [0,2,2] = RankThreeUpper.follow 0 [0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q45 M)
  · exact (.cons (h181 M hx hz) (.cons (h184 M hx hz) (.cons (h186 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h184 M hx hz)) .nil))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h181 M hx hz)) .nil)
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h410 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q102 M) 2 = (q102 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q102 M)) (pre := [0,2,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .tz
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q102 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h324 M hx hz)) (.cons (h326 M hx hz) (.cons (h324 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h125 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q31 M) 1 = (q31 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,1,3,0,2]) (post := [2,0,3,1,3,1,2,0,3,1,3,2,0,1,2,0,3,1,3,1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,0] = RankThreeUpper.follow 0 [0,1,0,1,2,0,2,1,0,1,2,0,1,0,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h66 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h66 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) (.cons (h1 M hx hz) .nil))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h91 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q22 M) 3 = (q22 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,1,0,2,1]) (post := [1,2,0,1,3,1,2,0,1,3,2,0,1,2,0,1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,2,0,1] = RankThreeUpper.follow 0 [0,2,0,2,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) (.cons (h49 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h49 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h1 M hx hz) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h1 M hx hz) .nil))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h209 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q52 M) 1 = (q52 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,1,3,0,2,3]) (post := [3,2,0,3,1,3,2,0,3,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,1,0,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h66 M hx hz) (.cons (h127 M hx hz) .nil))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h127 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h66 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) .nil)))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h133 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q33 M) 1 = (q33 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,0,2,1,0,2,3]) (post := [3,2,0,1,2,0,3,2,0,3,1,3,2,0,1,2,0,3,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,2,0,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,0,2,1,0,1,2,1,2,0,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h14 M hx hz) (.cons (h29 M hx hz) (.cons (h40 M hx hz) (.cons (h42 M hx hz) (.cons (h75 M hx hz) .nil)))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h75 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h42 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h40 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h29 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) .nil))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h365 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q91 M) 1 = (q91 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,1,3,0,2,3,0,2]) (post := [2,0,3,2,0,3,1,2,0,3,2,0,3,1,2,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,2,0] = RankThreeUpper.follow 0 [1,2,0,1,2,1,2,0,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h66 M hx hz) (.cons (h127 M hx hz) (.cons (h208 M hx hz) (.cons (h310 M hx hz) .nil))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h310 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h127 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h66 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h10 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h31 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) .nil)))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h177 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q44 M) 1 = (q44 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,1,0,2,1,0,2,3]) (post := [3,2,0,1,2,0,1,3,2,0,3,1,3,2,0,1,2,0,3,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,2,0,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,0,2,1,0,1,2,1,0,2,0,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) (.cons (h49 M hx hz) (.cons (h56 M hx hz) (.cons (h58 M hx hz) (.cons (h107 M hx hz) .nil))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h107 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h58 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h56 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h49 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) .nil)))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h170 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q65 M) 2 = (q42 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,1,0,2,3,0,2,1,0]) (post := [1,3,1,2,0,3,1,2,0,3,2,0,1,2,0,1,3,1])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,2,1,2,0,2] = RankThreeUpper.follow 0 [0,1,0,2,0,2,1,2,0,1,2,0,1,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (h154 M hx hz) (.cons (h249 M hx hz) (.cons (h260 M hx hz) .nil)))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h101 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h55 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h29 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h1 M hx hz) (.cons (h3 M hx hz) (.cons (h1 M hx hz) .nil))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h413 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q103 M) 1 = (q103 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,2,3,0,2,1,3,0,2,3,0,2]) (post := [2,0,3,2,0,3,1,2,0,3,2,0,3,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,2,0,1,2,1,2,0] = RankThreeUpper.follow 0 [1,0,1,2,1,2,0,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h14 M hx hz) (.cons (h29 M hx hz) (.cons (h55 M hx hz) (.cons (h100 M hx hz) (.cons (h166 M hx hz) (.cons (h271 M hx hz) (.cons (h380 M hx hz) (.cons (h414 M hx hz) .nil))))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h414 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h380 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h271 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h166 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h100 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h55 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h29 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h3 M hx hz) .nil)))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h435 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q108 M) 3 = (q108 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [1,0,2,1,3,1,0,2,3,1]) (post := [1,3,2,0,1,3,1,2,0,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [0,2,0,1,0,2,1,0,1] = RankThreeUpper.follow 0 [1,0,2,0,1,0,2,1,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (h13 M hx hz) (.cons (h16 M hx hz) (.cons (h18 M hx hz) (.cons (h33 M hx hz) (.cons (h59 M hx hz) (.cons (h109 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h184 M hx hz)) (.cons (h282 M hx hz) (.cons (h283 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h385 M hx hz)) .nil))))))))))
  · exact (.cons (h385 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h283 M hx hz)) (.cons (h282 M hx hz) (.cons (h184 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h109 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (h15 M hx hz) .nil)))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h473 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q118 M) 1 = (q118 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q16 M)) (pre := [0,2,3,1,3,0,2,3]) (post := [3,2,0,3,1,3,2,0,3,1,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,1,0,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q16 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (h38 M hx hz) (.cons (h71 M hx hz) (.cons (h129 M hx hz) (.cons (h219 M hx hz) (.cons (h324 M hx hz) (.cons (h410 M hx hz) (.cons (h411 M hx hz) .nil))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h411 M hx hz)) (.cons (h410 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h324 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h219 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h129 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h67 M hx hz) (.cons (h65 M hx hz) (.cons (h67 M hx hz) .nil)))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h69 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q17 M) 1 = (q17 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q9 M)) (pre := [0,2,0]) (post := [2,0,1,0,2,0,1,0,2,0,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [2,1] = RankThreeUpper.follow 0 [1,2,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q9 M)
  · exact (.cons (h36 M hx hz) (.cons (h66 M hx hz) (.cons (h68 M hx hz) .nil)))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h65 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (h38 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h68 M hx hz)) (.cons (h125 M hx hz) (.cons (h68 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h65 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) .nil))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h221 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q55 M) 1 = (q55 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q33 M)) (pre := [0]) (post := [2,0,1,0,2,0,1,0,2,0,1,0,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1] = RankThreeUpper.follow 0 [2,1,2,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q33 M)
  · exact (.cons (h132 M hx hz) .nil)
  · exact (.cons (h222 M hx hz) (.cons (h224 M hx hz) (.cons (h225 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h224 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h222 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h132 M hx hz)) (.cons (h133 M hx hz) (.cons (h132 M hx hz) (.cons (h222 M hx hz) (.cons (h224 M hx hz) (.cons (h225 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h224 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h222 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h132 M hx hz)) .nil))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h277 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q69 M) 1 = (q69 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q69 M)) (pre := [0,1,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,1] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q69 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h176 M hx hz)) (.cons (h177 M hx hz) (.cons (h176 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h309 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q77 M) 1 = (q77 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q77 M)) (pre := [0,1,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,1] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q77 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (h209 M hx hz) (.cons (h208 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h313 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q78 M) 1 = (q78 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q77 M)) (pre := [0,2,0,1,0]) (post := [2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [2,1,1] = RankThreeUpper.follow 0 [2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q77 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (h210 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h312 M hx hz)) (.cons (h365 M hx hz) (.cons (h312 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h210 M hx hz)) (.cons (h208 M hx hz) .nil))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h142 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q35 M) 2 = (q35 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,2,3,0,1]) (post := [1,0,3,2,3,2,1,0,3,2,3,1,0,2,1,0,3,2,3,2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,0] = RankThreeUpper.follow 0 [0,1,0,1,2,0,2,1,0,1,2,0,1,0,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (h23 M hx hz) (.cons (h44 M hx hz) (.cons (h81 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h81 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h44 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h3 M hx hz) (.cons (h2 M hx hz) .nil))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h99 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q24 M) 3 = (q24 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,2,0,1,2]) (post := [2,1,0,2,3,2,1,0,2,3,1,0,2,1,0,2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,0,2,0,1] = RankThreeUpper.follow 0 [0,2,0,2,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h29 M hx hz) (.cons (h54 M hx hz) .nil)))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h54 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h29 M hx hz)) (.cons (h20 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h2 M hx hz) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h2 M hx hz) .nil))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h234 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q58 M) 2 = (q58 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,2,3,0,1,3]) (post := [3,1,0,3,2,3,1,0,3,2,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,1,0,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (h23 M hx hz) (.cons (h44 M hx hz) (.cons (h81 M hx hz) (.cons (h143 M hx hz) .nil))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h143 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h81 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h44 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h3 M hx hz) .nil)))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h110 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q27 M) 2 = (q27 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,0,1,2,0,1,3]) (post := [3,1,0,2,1,0,3,1,0,3,2,3,1,0,2,1,0,3,2,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,2,0,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,0,2,1,0,1,2,1,2,0,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h13 M hx hz) (.cons (h26 M hx hz) (.cons (h32 M hx hz) (.cons (h33 M hx hz) (.cons (h59 M hx hz) .nil)))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h3 M hx hz) .nil))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h358 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q89 M) 2 = (q89 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,0,1,2,3,0,1,3]) (post := [3,1,0,3,2,3,1,0,3,2,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,2,0,1,2,1,0] = RankThreeUpper.follow 0 [1,2,0,1,2,1,0,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h13 M hx hz) (.cons (h26 M hx hz) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (h153 M hx hz) (.cons (h247 M hx hz) .nil))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h247 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h153 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h27 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) .nil)))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h278 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q69 M) 2 = (q69 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,2,0,1,2,0,1,3,0,1]) (post := [1,0,3,2,1,0,2,3,1,0,3,2,1,0,3,2,3,1,0,2,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,0,2,0,2,1,2,0] = RankThreeUpper.follow 0 [1,2,0,2,1,0,1,2,0,1,2,1,0,2,0,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h29 M hx hz) (.cons (h54 M hx hz) (.cons (h72 M hx hz) (.cons (h73 M hx hz) (.cons (h107 M hx hz) (.cons (h176 M hx hz) (.cons (h277 M hx hz) .nil))))))))))))
  · exact (.cons (h277 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h176 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h107 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h58 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h27 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) .nil)))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h279 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q69 M) 3 = (q69 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,2,0,1,2,0,1,3,0,1]) (post := [1,0,3,1,0,2,1,0,2,3,2,1,0,2,3,1,0,2,1,0,2])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,0,2,0,2,1,2,1] = RankThreeUpper.follow 0 [0,2,0,2,1,0,2,0,1,0,2,0,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h10 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h29 M hx hz) (.cons (h54 M hx hz) (.cons (h72 M hx hz) (.cons (h73 M hx hz) (.cons (h107 M hx hz) (.cons (h176 M hx hz) (.cons (h277 M hx hz) .nil))))))))))))
  · exact (.cons (h277 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h176 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h107 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h73 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h72 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h54 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h29 M hx hz)) (.cons (h20 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h2 M hx hz) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h2 M hx hz) .nil)))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h386 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q96 M) 2 = (q96 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,0,1,2,3,0,1,3,0,1]) (post := [1,0,3,1,0,3,2,1,0,3,1,0,3,2,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,2,0,1,2,1,2,0] = RankThreeUpper.follow 0 [1,0,1,2,1,2,0,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h13 M hx hz) (.cons (h26 M hx hz) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (h153 M hx hz) (.cons (h247 M hx hz) (.cons (h356 M hx hz) (.cons (h385 M hx hz) .nil))))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h385 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h356 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h247 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h153 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h3 M hx hz) .nil)))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h191 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q47 M) 3 = (q47 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,2,3,0,1]) (post := [1,0,3,1,0,3,1,0,2,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,0,1,2,1] = RankThreeUpper.follow 0 [2,0,2,1,2,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (h18 M hx hz) (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (h113 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h113 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) (.cons (h33 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h56 M hx hz)) (.cons (h91 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h49 M hx hz)) (.cons (h32 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) .nil)))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h400 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q100 M) 0 = (q117 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,3,2,3,0,1,3]) (post := [1,3,1,0,3,1,0,2,3,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,2] = RankThreeUpper.follow 0 [2,1,0,2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (h71 M hx hz) (.cons (h128 M hx hz) (.cons (h213 M hx hz) (.cons (h319 M hx hz) .nil))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h397 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h311 M hx hz)) (.cons (h309 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h127 M hx hz)) (.cons (h125 M hx hz) (.cons (h68 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) .nil)))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h321 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q80 M) 1 = (q100 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,3,2,0,1,3,0,1,3,0]) (post := [3,1,0,3,2,3,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
    have hword : RankThreeUpper.follow 0 [2,1,0,2,1,2,1,2] = RankThreeUpper.follow 0 [2,1,0,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h68 M hx hz)) (.cons (h125 M hx hz) (.cons (h127 M hx hz) (.cons (h208 M hx hz) (.cons (h309 M hx hz) (.cons (h311 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h320 M hx hz)) .nil)))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h319 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h213 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h128 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) .nil))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h86 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q21 M) 2 = (q21 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q21 M)) (pre := [0,2,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q21 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h84 M hx hz)) (.cons (h142 M hx hz) (.cons (h84 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h334 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q83 M) 2 = (q83 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q21 M)) (pre := [3,2,0,2,3,0,2,2,3,0,2,0]) (post := [3,2,2,0,3,2,0,2,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,0,2,1,2,0,1,2,2] = RankThreeUpper.follow 0 [1,0,2,1,2,0,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q21 M)
  · exact (.cons (h87 M hx hz) (.cons (h146 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h240 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h238 M hx hz)) (.cons (h239 M hx hz) (.cons (h344 M hx hz) (.cons (h418 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h418 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h335 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h232 M hx hz)) (.cons (h234 M hx hz) (.cons (h232 M hx hz) .nil))))))))))))
  · exact (.cons (h335 M hx hz) (.cons (h418 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h418 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h344 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h239 M hx hz)) (.cons (h238 M hx hz) (.cons (h240 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h146 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h87 M hx hz)) .nil)))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h346 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q86 M) 2 = (q105 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q35 M)) (pre := [3,0,2,3,0]) (post := [3,2,0,3,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,2,1,2] = RankThreeUpper.follow 0 [2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q35 M)
  · exact (.cons (h143 M hx hz) (.cons (h232 M hx hz) (.cons (h334 M hx hz) (.cons (h335 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h344 M hx hz)) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h343 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h238 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h144 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h87 M hx hz)) (.cons (h86 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h84 M hx hz)) .nil))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h350 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q87 M) 2 = (q87 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q35 M)) (pre := [0,2,3,2,3]) (post := [3,2,3,2,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,0,1,0] = RankThreeUpper.follow 0 [2,0,1,0,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q35 M)
  · exact (.cons (h84 M hx hz) (.cons (h86 M hx hz) (.cons (h87 M hx hz) (.cons (h146 M hx hz) (.cons (h243 M hx hz) .nil)))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h243 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h146 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h87 M hx hz)) (.cons (h86 M hx hz) (.cons (h86 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h84 M hx hz)) .nil))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h420 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q105 M) 0 = (q119 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q35 M)) (pre := [0,2,3,0,2,3]) (post := [2,3,2,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,1,2,1,2] = RankThreeUpper.follow 0 [1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q35 M)
  · exact (.cons (h84 M hx hz) (.cons (h86 M hx hz) (.cons (h87 M hx hz) (.cons (h144 M hx hz) (.cons (h238 M hx hz) (.cons (h343 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h418 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h335 M hx hz)) (.cons (h334 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h232 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h143 M hx hz)) .nil)))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h510 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q127 M) 2 = (q127 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q35 M)) (pre := [3,0,2,3,2,3]) (post := [3,2,3,2,2,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,2,1,0,1,0] = RankThreeUpper.follow 0 [1,2,0,1,0,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q35 M)
  · exact (.cons (h143 M hx hz) (.cons (h232 M hx hz) (.cons (h334 M hx hz) (.cons (h335 M hx hz) (.cons (h418 M hx hz) (.cons (h479 M hx hz) .nil))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h479 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h418 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h335 M hx hz)) (.cons (h334 M hx hz) (.cons (h334 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h232 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h143 M hx hz)) .nil)))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h182 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q45 M) 2 = (q45 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q45 M)) (pre := [0,2,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q45 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h108 M hx hz)) (.cons (h110 M hx hz) (.cons (h108 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h480 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q120 M) 0 = (q127 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q106 M)) (pre := [3]) (post := [2,3,2,0,3,2,0,3,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [1,2] = RankThreeUpper.follow 0 [2,1,2,1,2,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q106 M)
  · exact (.cons (h427 M hx hz) .nil)
  · exact (.cons (h510 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h479 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h418 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h344 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h239 M hx hz)) (.cons (h238 M hx hz) (.cons (h240 M hx hz) (.cons (h243 M hx hz) (.cons (h350 M hx hz) (.cons (h348 M hx hz) .nil))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h426 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q106 M) 2 = (q106 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q106 M)) (pre := [0,2,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q106 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h348 M hx hz)) (.cons (h350 M hx hz) (.cons (h348 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h434 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q108 M) 2 = (q108 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q108 M)) (pre := [0,2,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q108 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h356 M hx hz)) (.cons (h358 M hx hz) (.cons (h356 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h438 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q109 M) 2 = (q109 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q109 M)) (pre := [0,2,0]) (post := [])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
    have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q109 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h384 M hx hz)) (.cons (h386 M hx hz) (.cons (h384 M hx hz) .nil)))
  · exact .nil
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h137 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q34 M) 1 = (q48 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,0,2,0,1,3,0]) (post := [3,2,0,1,0,3,1,0,3,2,0,1,0,3,1,0,3,2,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,2,1,0,1] = RankThreeUpper.follow 0 [0,1,2,0,1,0,1,2,0,1,0,1,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h14 M hx hz) (.cons (h20 M hx hz) (.cons (h21 M hx hz) (.cons (h43 M hx hz) (.cons (h76 M hx hz) .nil)))))))))
  · exact (.cons (h195 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h114 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (h61 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h116 M hx hz)) (.cons (h191 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h113 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) .nil))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h138 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q34 M) 2 = (q47 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,0,2,0,1,3,0]) (post := [3,1,0,3,2,0,3,1,0,3,2,0,3,1,0,2,0,3,2,0,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,2,1,0,2] = RankThreeUpper.follow 0 [1,2,0,2,1,0,2,0,1,0,2,0,1,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h14 M hx hz) (.cons (h20 M hx hz) (.cons (h21 M hx hz) (.cons (h43 M hx hz) (.cons (h76 M hx hz) .nil)))))))))
  · exact (.cons (h191 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h113 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h35 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h18 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h27 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h13 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) .nil))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h78 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q29 M) 2 = (q19 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,0,1,0,2,3,0,1,0]) (post := [3,2,0,3,2,0,1,0,3,2,0,3,1,0,3,2,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,1,2,0,1,2] = RankThreeUpper.follow 0 [0,1,2,0,1,0,2,0,1,2,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h13 M hx hz) (.cons (h16 M hx hz) (.cons (h18 M hx hz) (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (h113 M hx hz) (.cons (h116 M hx hz) .nil)))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h43 M hx hz)) (.cons (h42 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h72 M hx hz)) (.cons (h99 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h54 M hx hz)) (.cons (h40 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h21 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h31 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) .nil))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h77 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q30 M) 1 = (q19 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q0 M)) (pre := [0,1,3,0,1,0,2,3,0,2,0]) (post := [3,2,0,3,2,0,1,0,2,0,3,2,0,3,1,0,2,0,3,2,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,1,2,0,2,1] = RankThreeUpper.follow 0 [0,1,2,0,2,1,0,2,0,2,1,2,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q0 M)
  · exact (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h13 M hx hz) (.cons (h16 M hx hz) (.cons (h18 M hx hz) (.cons (h35 M hx hz) (.cons (h60 M hx hz) (.cons (h114 M hx hz) (.cons (h120 M hx hz) .nil)))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h43 M hx hz)) (.cons (h42 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h72 M hx hz)) (.cons (h99 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h54 M hx hz)) (.cons (h40 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h21 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h14 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h7 M hx hz)) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h1 M hx hz) (.cons (h0 M hx hz) (.cons (h6 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) (.cons (h2 M hx hz) (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h0 M hx hz)) (.cons (h3 M hx hz) .nil))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h237 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q59 M) 1 = (q76 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,2,3,0,1,0,2,3,0]) (post := [3,2,0,3,1,0,3,2,0,3,1,0,3,2,0,1,0,3,1,0,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [2,0,1,2,0,1] = RankThreeUpper.follow 0 [2,1,0,1,2,0,1,0,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h10 M hx hz) (.cons (h23 M hx hz) (.cons (h44 M hx hz) (.cons (h81 M hx hz) (.cons (h84 M hx hz) (.cons (h86 M hx hz) (.cons (h87 M hx hz) (.cons (h144 M hx hz) .nil)))))))))
  · exact (.cons (h307 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h214 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h128 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h71 M hx hz)) (.cons (h69 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h68 M hx hz)) (.cons (h127 M hx hz) (.cons (h210 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h312 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h251 M hx hz)) (.cons (h249 M hx hz) (.cons (h260 M hx hz) (.cons (h263 M hx hz) (.cons (h170 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h168 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h165 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h100 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h55 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h29 M hx hz)) (.cons (h20 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (h8 M hx hz) .nil))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h218 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q54 M) 2 = (q71 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,3,0,1,0,2,3,0,1,0]) (post := [3,2,0,3,2,0,1,0,3,2,0,3,1,0,3,2,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,1,2,0,1,2] = RankThreeUpper.follow 0 [0,1,2,0,1,0,2,0,1,2,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h65 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (h38 M hx hz) (.cons (h71 M hx hz) (.cons (h128 M hx hz) (.cons (h213 M hx hz) (.cons (h216 M hx hz) .nil)))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h187 M hx hz)) (.cons (h186 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h184 M hx hz)) (.cons (h283 M hx hz) (.cons (h386 M hx hz) (.cons (h384 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h357 M hx hz)) (.cons (h356 M hx hz) (.cons (h435 M hx hz) (.cons (h434 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h356 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h247 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h153 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) (.cons (h15 M hx hz) .nil))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h241 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q60 M) 1 = (q75 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,2,3,0,1,0,2,3,0,2,0]) (post := [2,0,1,0,3,1,0,2,0,3,1,0,2,0,3,2,0,1,0,2,0,1,0,3,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [2,0,1,2,0,2,1] = RankThreeUpper.follow 0 [1,0,1,2,1,2,0,2,1,0,2,1,0,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h10 M hx hz) (.cons (h23 M hx hz) (.cons (h44 M hx hz) (.cons (h81 M hx hz) (.cons (h84 M hx hz) (.cons (h86 M hx hz) (.cons (h87 M hx hz) (.cons (h144 M hx hz) (.cons (h238 M hx hz) (.cons (h240 M hx hz) .nil)))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h202 M hx hz)) (.cons (h200 M hx hz) (.cons (h297 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h284 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h187 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h109 M hx hz)) (.cons (h108 M hx hz) (.cons (h182 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h108 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h68 M hx hz)) (.cons (h125 M hx hz) (.cons (h68 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h65 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) .nil))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h227 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q56 M) 3 = (q75 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,2,0,1,0,2,3,0,1,0,2]) (post := [2,0,1,0,3,1,0,2,0,3,1,0,3,2,0,1,0,3,1,0,2,0,3,2,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [2,1,2,0,1,2,0] = RankThreeUpper.follow 0 [0,1,2,0,2,1,0,1,2,0,1,0,2,1,0,1,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h10 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h20 M hx hz)) (.cons (h29 M hx hz) (.cons (h40 M hx hz) (.cons (h42 M hx hz) (.cons (h75 M hx hz) (.cons (h132 M hx hz) (.cons (h221 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h132 M hx hz)) (.cons (h134 M hx hz) .nil)))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h202 M hx hz)) (.cons (h200 M hx hz) (.cons (h297 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h284 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h187 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h109 M hx hz)) (.cons (h108 M hx hz) (.cons (h182 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h108 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h33 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h32 M hx hz)) (.cons (h51 M hx hz) (.cons (h94 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h160 M hx hz)) (.cons (h249 M hx hz) (.cons (h260 M hx hz) (.cons (h263 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h161 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h160 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h154 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) (.cons (h15 M hx hz) .nil))))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h470 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q117 M) 2 = (q122 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,3,0,1,0,2,3,0,1,3,0]) (post := [3,1,0,3,2,0,3,1,0,3,2,0,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,1,2,0,1,0,2] = RankThreeUpper.follow 0 [0,1,2,0,1,0,2,0,1,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h65 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (h38 M hx hz) (.cons (h71 M hx hz) (.cons (h128 M hx hz) (.cons (h213 M hx hz) (.cons (h319 M hx hz) (.cons (h400 M hx hz) .nil))))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h439 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h357 M hx hz)) (.cons (h356 M hx hz) (.cons (h435 M hx hz) (.cons (h434 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h356 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h247 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h153 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h92 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h51 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h26 M hx hz)) (.cons (h16 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) (.cons (h15 M hx hz) .nil)))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h417 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q112 M) 1 = (q104 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,3,0,2,3,0,1,3,0,2,0]) (post := [3,1,0,3,1,0,2,0,3,1,0,3,2,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,2,0,1,0,2,1] = RankThreeUpper.follow 0 [0,2,0,1,0,2,1,0,1,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h66 M hx hz) (.cons (h127 M hx hz) (.cons (h208 M hx hz) (.cons (h309 M hx hz) (.cons (h311 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h320 M hx hz)) (.cons (h322 M hx hz) (.cons (h404 M hx hz) .nil))))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h335 M hx hz)) (.cons (h333 M hx hz) (.cons (h336 M hx hz) (.cons (h339 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h233 M hx hz)) (.cons (h232 M hx hz) (.cons (h334 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h232 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h143 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h81 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h44 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (h8 M hx hz) (.cons (h15 M hx hz) .nil)))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h402 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q115 M) 2 = (q100 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,0,2,3,0,1,3,0,1,0,2,3,0]) (post := [1,0,3,1,0,2,0,1,0,3,1,0,2,0,3,2,0,3,1,0,3])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,2,0,1,0,1,2,0,2] = RankThreeUpper.follow 0 [0,1,0,2,0,2,1,0,1,2,1,0,1] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) (.cons (h51 M hx hz) (.cons (h92 M hx hz) (.cons (h153 M hx hz) (.cons (h247 M hx hz) (.cons (h356 M hx hz) (.cons (h385 M hx hz) (.cons (h384 M hx hz) (.cons (h438 M hx hz) (.cons (h439 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h460 M hx hz)) .nil))))))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h321 M hx hz)) (.cons (h320 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h311 M hx hz)) (.cons (h309 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (h210 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h312 M hx hz)) (.cons (h365 M hx hz) (.cons (h312 M hx hz) (.cons (h315 M hx hz) (.cons (h313 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h312 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h310 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h208 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h127 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h66 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) (.cons (h15 M hx hz) .nil)))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h341 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q98 M) 1 = (q85 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q3 M)) (pre := [0,1,0,2,0,1,3,0,1,0,2,3,0,1,0,2,0]) (post := [2,0,3,1,0,2,0,3,2,0,1,0,3,2,0,1,0,2,0,1,0,3,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,2,1,0,1,2,0,1,2,1] = RankThreeUpper.follow 0 [1,0,1,2,1,2,0,1,2,0,2,1,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q3 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h8 M hx hz)) (.cons (h9 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h16 M hx hz)) (.cons (h26 M hx hz) (.cons (h32 M hx hz) (.cons (h33 M hx hz) (.cons (h59 M hx hz) (.cons (h108 M hx hz) (.cons (h181 M hx hz) (.cons (h184 M hx hz) (.cons (h186 M hx hz) (.cons (h187 M hx hz) (.cons (h284 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h297 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h200 M hx hz)) (.cons (h202 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h300 M hx hz)) .nil)))))))))))))))))
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h238 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h144 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h87 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h45 M hx hz)) (.cons (h44 M hx hz) (.cons (h82 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h44 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h23 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h10 M hx hz)) (.cons (h8 M hx hz) (.cons (h13 M hx hz) (.cons (h16 M hx hz) (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h68 M hx hz)) (.cons (h125 M hx hz) (.cons (h68 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h38 M hx hz)) (.cons (h36 M hx hz) (.cons (h65 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h36 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h19 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h9 M hx hz)) (.cons (h8 M hx hz) .nil))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h409 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q102 M) 1 = (q102 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q28 M)) (pre := [0,1,3,0,1,0,2,3,0]) (post := [2,0,3,2,0,1,0,2,0,1,0,3,1,0,2,0,3,1,0,2,0,3,2,0,1,0,2,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [1,0,1,2,0,1] = RankThreeUpper.follow 0 [2,1,2,0,2,1,0,2,1,0,1,2,1,2,0,2] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q28 M)
  · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h60 M hx hz)) (.cons (h61 M hx hz) (.cons (h119 M hx hz) (.cons (h200 M hx hz) (.cons (h297 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h284 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h218 M hx hz)) (.cons (h219 M hx hz) (.cons (h324 M hx hz) .nil)))))))))
  · exact (.cons (h410 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h324 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h219 M hx hz)) (.cons (h218 M hx hz) (.cons (h284 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h297 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h200 M hx hz)) (.cons (h202 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h300 M hx hz)) (.cons (h341 M hx hz) (.cons (h240 M hx hz) (.cons (h243 M hx hz) (.cons (h349 M hx hz) (.cons (h348 M hx hz) (.cons (h426 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h348 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h243 M hx hz)) (.cons (h241 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h300 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h298 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h200 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h119 M hx hz)) (.cons (h78 M hx hz) (.cons (h76 M hx hz) (.cons (h137 M hx hz) (.cons (h120 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h62 M hx hz)) (.cons (h60 M hx hz) .nil))))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option linter.unusedVariables false in
private theorem h472 (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) : step M (eraseMark M) (q126 M) 0 = (q118 M) := by
  apply fill M (eraseMark M) (eraseSq M) (start := (q28 M)) (pre := [3,0,1,3,0,1,0,2,3]) (post := [1,3,2,0,3,1,0,3,2,0,1,0,3,1,0,3,1,0,2,0,1,0])
  · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
    have hword : RankThreeUpper.follow 0 [0,1,0,1,2,0,1] = RankThreeUpper.follow 0 [1,2,1,0,1,0,1,2,0,1,0,2,0] := by decide +kernel
    exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) (q28 M)
  · exact (.cons (h115 M hx hz) (.cons (h196 M hx hz) (.cons (h253 M hx hz) (.cons (h371 M hx hz) (.cons (h444 M hx hz) (.cons (h461 M hx hz) (.cons (h460 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h470 M hx hz)) (.cons (h471 M hx hz) .nil)))))))))
  · exact (.cons (h473 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h411 M hx hz)) (.cons (h410 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h324 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h219 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h129 M hx hz)) (.cons (h128 M hx hz) (.cons (h215 M hx hz) (.cons (h322 M hx hz) (.cons (h404 M hx hz) (.cons (h417 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h344 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h239 M hx hz)) (.cons (h237 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h204 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h123 M hx hz)) (.cons (h77 M hx hz) (.cons (h76 M hx hz) (.cons (h138 M hx hz) (.cons (h116 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h61 M hx hz)) (.cons (h60 M hx hz) .nil))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem endpoints (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    let f := fun w => walk M (eraseMark M) M.one (CayleyRelators.red w)
    f transportLeft = f transportRight ∧
    f splitLeft = f (factorOne ++ factorTwo) ∧
    f (factorOne ++ factorTwo) = f (factorTwo ++ factorOne) := by
  dsimp only
  have path0 : Path M (eraseMark M) (q0 M) [0,1,3,1,3,2,1,3,1,3,2,0,1,3,1,3,2,1,3,1,3,2] (q102 M) := (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h38 M hx hz) (.cons (h69 M hx hz) (.cons (h71 M hx hz) (.cons (h129 M hx hz) (.cons (h219 M hx hz) (.cons (h326 M hx hz) (.cons (h324 M hx hz) (.cons (h409 M hx hz) (.cons (h411 M hx hz) (.cons (h473 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h411 M hx hz)) (.cons (h410 M hx hz) (.cons (h409 M hx hz) (.cons (h411 M hx hz) (.cons (h473 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h411 M hx hz)) (.cons (h410 M hx hz) .nil))))))))))))))))))))))
  have path1 : Path M (eraseMark M) (q0 M) [0,3,0,3,1,0,3,0,3,1,2,0,3,0,3,1,0,3,0,3,1,2] (q102 M) := (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h15 M hx hz) (.cons (h13 M hx hz) (.cons (h16 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h67 M hx hz) (.cons (h65 M hx hz) (.cons (h66 M hx hz) (.cons (h68 M hx hz) (.cons (h71 M hx hz) (.cons (h128 M hx hz) (.cons (h215 M hx hz) (.cons (h321 M hx hz) (.cons (h400 M hx hz) (.cons (h471 M hx hz) (.cons (h472 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h411 M hx hz)) (.cons (h409 M hx hz) (.cons (h410 M hx hz) .nil))))))))))))))))))))))
  have path2 : Path M (eraseMark M) (q0 M) [0,1,2,1,2,3,1,2,1,2,3,0,1,2,1,2,3,1,2,1,2,3] (q69 M) := (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (h5 M hx hz) (.cons (h6 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h18 M hx hz) (.cons (h33 M hx hz) (.cons (h58 M hx hz) (.cons (h107 M hx hz) (.cons (h176 M hx hz) (.cons (h277 M hx hz) (.cons (h278 M hx hz) (.cons (h277 M hx hz) (.cons (h278 M hx hz) (.cons (h279 M hx hz) (.cons (h277 M hx hz) (.cons (h278 M hx hz) (.cons (h277 M hx hz) (.cons (h278 M hx hz) (.cons (h279 M hx hz) .nil))))))))))))))))))))))
  have path3 : Path M (eraseMark M) (q0 M) [0,3,0,3,2,0,3,0,3,2,1,0,3,0,3,2,0,3,0,3,2,1,0,1,3,1,3,0,1,3,1,3,2,0,1,3,1,3,0,1,3,1,3,2] (q69 M) := (.cons (h0 M hx hz) (.cons (h7 M hx hz) (.cons (h8 M hx hz) (.cons (h15 M hx hz) (.cons (h14 M hx hz) (.cons (h20 M hx hz) (.cons (h23 M hx hz) (.cons (h44 M hx hz) (.cons (h83 M hx hz) (.cons (h82 M hx hz) (.cons (h81 M hx hz) (.cons (h84 M hx hz) (.cons (h87 M hx hz) (.cons (h144 M hx hz) (.cons (h239 M hx hz) (.cons (h346 M hx hz) (.cons (h420 M hx hz) (.cons (h479 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h480 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h427 M hx hz)) (.cons (h426 M hx hz) (.cons (h425 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h348 M hx hz)) (.cons (h349 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h243 M hx hz)) (.cons (h241 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h227 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h224 M hx hz)) (.cons (h329 M hx hz) (.cons (h331 M hx hz) (.cons (h413 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h331 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h222 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h132 M hx hz)) (.cons (h133 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h75 M hx hz)) (.cons (h73 M hx hz) (.cons (h107 M hx hz) (.cons (h176 M hx hz) (.cons (h277 M hx hz) (.cons (h279 M hx hz) (.cons (h277 M hx hz) (.cons (h279 M hx hz) (.cons (h278 M hx hz) .nil))))))))))))))))))))))))))))))))))))))))))))
  have path4 : Path M (eraseMark M) (q0 M) [0,1,3,1,3,0,1,3,1,3,2,0,1,3,1,3,0,1,3,1,3,2,0,3,0,3,2,0,3,0,3,2,1,0,3,0,3,2,0,3,0,3,2,1] (q69 M) := (.cons (h0 M hx hz) (.cons (h5 M hx hz) (.cons (h7 M hx hz) (.cons (h9 M hx hz) (.cons (h19 M hx hz) (.cons (h36 M hx hz) (.cons (h65 M hx hz) (.cons (h67 M hx hz) (.cons (h65 M hx hz) (.cons (h67 M hx hz) (.cons (h66 M hx hz) (.cons (h68 M hx hz) (.cons (h69 M hx hz) (.cons (h71 M hx hz) (.cons (h129 M hx hz) (.cons (h219 M hx hz) (.cons (h324 M hx hz) (.cons (h409 M hx hz) (.cons (h411 M hx hz) (.cons (h473 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h411 M hx hz)) (.cons (h410 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h324 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h219 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h216 M hx hz)) (.cons (h319 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h402 M hx hz)) (.cons (h460 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h439 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h384 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h283 M hx hz)) (.cons (h282 M hx hz) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h181 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h108 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h59 M hx hz)) (.cons (reverseEdge M (eraseMark M) (eraseSq M) (h56 M hx hz)) (.cons (h91 M hx hz) (.cons (h90 M hx hz) (.cons (h104 M hx hz) (.cons (h107 M hx hz) (.cons (h176 M hx hz) (.cons (h279 M hx hz) (.cons (h278 M hx hz) (.cons (h277 M hx hz) .nil))))))))))))))))))))))))))))))))))))))))))))
  exact ⟨path0.walk_eq.trans path1.walk_eq.symm, path2.walk_eq.trans path3.walk_eq.symm, path3.walk_eq.trans path4.walk_eq.symm⟩
end UniversalInvolutionGroup.FirstConjugatorTrace
