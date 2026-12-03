import AdjacentLoopRules
import TwistedPaths

namespace UniversalInvolutionGroup.BalancedTrace
open TwistedPaths

def eraseMark (M : Model 4 A) (i : Fin 4) : A := if i = 0 then M.one else M.gen i

theorem eraseSq (M : Model 4 A) (i : Fin 4) : square M.mul (eraseMark M i) = M.one := by
  unfold eraseMark
  split
  · exact M.oneMul _
  · exact M.genSq _

def erased (M : Model 4 A) := M.rename (eraseMark M) (eraseSq M)

def commWord (u v : List (Fin 4)) := (u ++ v) ++ (u ++ v)

def short : List (Fin 4) :=
  CayleyRelators.red (commWord (commWord (commWord [1,0] [3]) [2,0]) [3])

private theorem fixed (M : Model 4 A) (i : Fin 4) (h : i ≠ 0) :
    step M (eraseMark M) M.one i = M.one := by
  simp only [step, eraseMark, if_neg h, M.oneMul, M.invMul, M.mulOne]

private theorem erasedComm (M : Model 4 A) (h : Fin 4) (nz : h ≠ 0) :
    (erased M).groupLaws.Commutes ((erased M).gen 0) ((erased M).gen h) := by
  change M.mul (eraseMark M 0) (eraseMark M h) = M.mul (eraseMark M h) (eraseMark M 0)
  simp [eraseMark, nz, M.oneMul, M.mulOne]

def plain : List (Fin 4) := commWord (commWord (commWord [1] [3]) [2]) [3]
def guardShort : List (Fin 4) := CayleyRelators.red ([0] ++ plain.reverse ++ [0] ++ plain)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem two_walks (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    (CayleyRelators.value M short = CayleyRelators.value (erased M) short) ∧
    (CayleyRelators.value M guardShort = CayleyRelators.value (erased M) guardShort) := by
  let q0 := walk M (eraseMark M) M.one []
  let q1 := walk M (eraseMark M) M.one [0]
  let q2 := walk M (eraseMark M) M.one [0,3]
  let q3 := walk M (eraseMark M) M.one [0,3,0]
  let q4 := walk M (eraseMark M) M.one [0,3,1]
  let q5 := walk M (eraseMark M) M.one [0,3,2]
  let q6 := walk M (eraseMark M) M.one [0,3,0,1]
  let q7 := walk M (eraseMark M) M.one [0,3,0,2]
  let q8 := walk M (eraseMark M) M.one [0,3,1,2]
  let q9 := walk M (eraseMark M) M.one [0,3,1,3]
  let q10 := walk M (eraseMark M) M.one [0,3,2,1]
  let q11 := walk M (eraseMark M) M.one [0,3,2,3]
  let q12 := walk M (eraseMark M) M.one [0,3,0,1,2]
  let q13 := walk M (eraseMark M) M.one [0,3,0,2,1]
  let q14 := walk M (eraseMark M) M.one [0,3,1,2,1]
  let q15 := walk M (eraseMark M) M.one [0,3,1,2,3]
  let q16 := walk M (eraseMark M) M.one [0,3,1,3,0]
  let q17 := walk M (eraseMark M) M.one [0,3,1,3,2]
  let q19 := walk M (eraseMark M) M.one [0,3,2,1,3]
  let q20 := walk M (eraseMark M) M.one [0,3,2,3,0]
  let q21 := walk M (eraseMark M) M.one [0,3,2,3,1]
  let q22 := walk M (eraseMark M) M.one [0,3,0,1,2,1]
  let q23 := walk M (eraseMark M) M.one [0,3,0,1,2,3]
  let q25 := walk M (eraseMark M) M.one [0,3,0,2,1,3]
  let q28 := walk M (eraseMark M) M.one [0,3,1,2,3,0]
  let q29 := walk M (eraseMark M) M.one [0,3,1,2,3,1]
  let q30 := walk M (eraseMark M) M.one [0,3,1,2,3,2]
  let q31 := walk M (eraseMark M) M.one [0,3,1,3,0,2]
  let q32 := walk M (eraseMark M) M.one [0,3,1,3,2,3]
  let q34 := walk M (eraseMark M) M.one [0,3,2,1,3,0]
  let q35 := walk M (eraseMark M) M.one [0,3,2,3,0,1]
  let q36 := walk M (eraseMark M) M.one [0,3,2,3,1,3]
  let q38 := walk M (eraseMark M) M.one [0,3,0,1,2,3,0]
  let q40 := walk M (eraseMark M) M.one [0,3,0,1,2,3,2]
  let q41 := walk M (eraseMark M) M.one [0,3,0,2,1,3,0]
  let q42 := walk M (eraseMark M) M.one [0,3,0,2,1,3,1]
  let q47 := walk M (eraseMark M) M.one [0,3,1,2,3,0,1]
  let q48 := walk M (eraseMark M) M.one [0,3,1,2,3,0,2]
  let q49 := walk M (eraseMark M) M.one [0,3,1,2,3,0,3]
  let q51 := walk M (eraseMark M) M.one [0,3,1,2,3,2,3]
  let q53 := walk M (eraseMark M) M.one [0,3,1,3,2,3,0]
  let q54 := walk M (eraseMark M) M.one [0,3,1,3,2,3,1]
  let q58 := walk M (eraseMark M) M.one [0,3,2,3,0,1,3]
  let q59 := walk M (eraseMark M) M.one [0,3,2,3,1,3,0]
  let q60 := walk M (eraseMark M) M.one [0,3,2,3,1,3,2]
  let q62 := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,2]
  let q63 := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3]
  let q65 := walk M (eraseMark M) M.one [0,3,0,1,2,3,2,1]
  let q66 := walk M (eraseMark M) M.one [0,3,0,2,1,3,0,1]
  let q73 := walk M (eraseMark M) M.one [0,3,1,2,3,0,3,2]
  let q76 := walk M (eraseMark M) M.one [0,3,1,2,3,2,3,0]
  let q81 := walk M (eraseMark M) M.one [0,3,1,3,2,3,1,3]
  let q83 := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,0]
  let q84 := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,1]
  let q85 := walk M (eraseMark M) M.one [0,3,2,3,1,3,0,2]
  let q86 := walk M (eraseMark M) M.one [0,3,2,3,1,3,0,3]
  let q90 := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,2,1]
  let q93 := walk M (eraseMark M) M.one [0,3,0,1,2,3,0,3,2]
  let q94 := walk M (eraseMark M) M.one [0,3,0,2,1,3,0,1,3]
  let q104 := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,0,3]
  let q105 := walk M (eraseMark M) M.one [0,3,2,3,1,3,0,2,3]
  let q119 := walk M (eraseMark M) M.one [0,3,2,3,0,1,3,0,3,2]
  have h1 : step M (eraseMark M) q0 1 = q0 := fixed M 1 (by decide)
  have h2 : step M (eraseMark M) q0 2 = q0 := fixed M 2 (by decide)
  have h3 : step M (eraseMark M) q0 3 = q0 := fixed M 3 (by decide)
  have h0 : step M (eraseMark M) q0 0 = q1 := rfl
  have h7 : step M (eraseMark M) q1 3 = q2 := rfl
  have h8 : step M (eraseMark M) q2 0 = q3 := rfl
  have h9 : step M (eraseMark M) q2 1 = q4 := rfl
  have h10 : step M (eraseMark M) q2 2 = q5 := rfl
  have h13 : step M (eraseMark M) q3 1 = q6 := rfl
  have h14 : step M (eraseMark M) q3 2 = q7 := rfl
  have h18 : step M (eraseMark M) q4 2 = q8 := rfl
  have h19 : step M (eraseMark M) q4 3 = q9 := rfl
  have h21 : step M (eraseMark M) q5 1 = q10 := rfl
  have h23 : step M (eraseMark M) q5 3 = q11 := rfl
  have h26 : step M (eraseMark M) q6 2 = q12 := rfl
  have h29 : step M (eraseMark M) q7 1 = q13 := rfl
  have h33 : step M (eraseMark M) q8 1 = q14 := rfl
  have h35 : step M (eraseMark M) q8 3 = q15 := rfl
  have h36 : step M (eraseMark M) q9 0 = q16 := rfl
  have h38 : step M (eraseMark M) q9 2 = q17 := rfl
  have h43 : step M (eraseMark M) q10 3 = q19 := rfl
  have h44 : step M (eraseMark M) q11 0 = q20 := rfl
  have h45 : step M (eraseMark M) q11 1 = q21 := rfl
  have h49 : step M (eraseMark M) q12 1 = q22 := rfl
  have h51 : step M (eraseMark M) q12 3 = q23 := rfl
  have h55 : step M (eraseMark M) q13 3 = q25 := rfl
  have h60 : step M (eraseMark M) q15 0 = q28 := rfl
  have h61 : step M (eraseMark M) q15 1 = q29 := rfl
  have h62 : step M (eraseMark M) q15 2 = q30 := rfl
  have h66 : step M (eraseMark M) q16 2 = q31 := rfl
  have h71 : step M (eraseMark M) q17 3 = q32 := rfl
  have h76 : step M (eraseMark M) q19 0 = q34 := rfl
  have h81 : step M (eraseMark M) q20 1 = q35 := rfl
  have h87 : step M (eraseMark M) q21 3 = q36 := rfl
  have h92 : step M (eraseMark M) q23 0 = q38 := rfl
  have h94 : step M (eraseMark M) q23 2 = q40 := rfl
  have h100 : step M (eraseMark M) q25 0 = q41 := rfl
  have h101 : step M (eraseMark M) q25 1 = q42 := rfl
  have h113 : step M (eraseMark M) q28 1 = q47 := rfl
  have h114 : step M (eraseMark M) q28 2 = q48 := rfl
  have h115 : step M (eraseMark M) q28 3 = q49 := rfl
  have h123 : step M (eraseMark M) q30 3 = q51 := rfl
  have h128 : step M (eraseMark M) q32 0 = q53 := rfl
  have h129 : step M (eraseMark M) q32 1 = q54 := rfl
  have h143 : step M (eraseMark M) q35 3 = q58 := rfl
  have h144 : step M (eraseMark M) q36 0 = q59 := rfl
  have h146 : step M (eraseMark M) q36 2 = q60 := rfl
  have h154 : step M (eraseMark M) q38 2 = q62 := rfl
  have h155 : step M (eraseMark M) q38 3 = q63 := rfl
  have h161 : step M (eraseMark M) q40 1 = q65 := rfl
  have h165 : step M (eraseMark M) q41 1 = q66 := rfl
  have h198 : step M (eraseMark M) q49 2 = q73 := rfl
  have h204 : step M (eraseMark M) q51 0 = q76 := rfl
  have h219 : step M (eraseMark M) q54 3 = q81 := rfl
  have h232 : step M (eraseMark M) q58 0 = q83 := rfl
  have h233 : step M (eraseMark M) q58 1 = q84 := rfl
  have h238 : step M (eraseMark M) q59 2 = q85 := rfl
  have h239 : step M (eraseMark M) q59 3 = q86 := rfl
  have h249 : step M (eraseMark M) q62 1 = q90 := rfl
  have h254 : step M (eraseMark M) q63 2 = q93 := rfl
  have h267 : step M (eraseMark M) q66 3 = q94 := rfl
  have h335 : step M (eraseMark M) q83 3 = q104 := rfl
  have h343 : step M (eraseMark M) q85 3 = q105 := rfl
  have h418 : step M (eraseMark M) q104 2 = q119 := rfl
  have h5 : step M (eraseMark M) q1 1 = q1 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0]) (post := [0,1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q0
    · exact (.cons h0 .nil)
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h1 .nil))
  have h16 : step M (eraseMark M) q6 0 = q4 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q2) (pre := [0,1]) (post := [1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q2
    · exact (.cons h8 (.cons h13 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) .nil)
  have h84 : step M (eraseMark M) q35 0 = q21 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q11) (pre := [0,1]) (post := [1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q11
    · exact (.cons h44 (.cons h81 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h45) .nil)
  have h116 : step M (eraseMark M) q47 0 = q29 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q15) (pre := [0,1]) (post := [1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q15
    · exact (.cons h60 (.cons h113 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h61) .nil)
  have h168 : step M (eraseMark M) q66 0 = q42 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q25) (pre := [0,1]) (post := [1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q25
    · exact (.cons h100 (.cons h165 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h101) .nil)
  have h6 : step M (eraseMark M) q1 2 = q1 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0]) (post := [0,2])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) q0
    · exact (.cons h0 .nil)
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h2 .nil))
  have h20 : step M (eraseMark M) q7 0 = q5 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q2) (pre := [0,2]) (post := [2])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) q2
    · exact (.cons h8 (.cons h14 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h10) .nil)
  have h32 : step M (eraseMark M) q12 0 = q8 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q4) (pre := [0,2]) (post := [2])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) q4
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h26 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h18) .nil)
  have h68 : step M (eraseMark M) q31 0 = q17 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q9) (pre := [0,2]) (post := [2])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) q9
    · exact (.cons h36 (.cons h66 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h38) .nil)
  have h120 : step M (eraseMark M) q48 0 = q30 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q15) (pre := [0,2]) (post := [2])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) q15
    · exact (.cons h60 (.cons h114 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h62) .nil)
  have h160 : step M (eraseMark M) q62 0 = q40 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q23) (pre := [0,2]) (post := [2])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) q23
    · exact (.cons h92 (.cons h154 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h94) .nil)
  have h240 : step M (eraseMark M) q85 0 = q60 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q36) (pre := [0,2]) (post := [2])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 2 hz) (AdjacentLoopRules.commLoop (erased M) 2 (erasedComm M 2 (by decide))) q36
    · exact (.cons h144 (.cons h238 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h146) .nil)
  have h40 : step M (eraseMark M) q13 0 = q10 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q5) (pre := [0,1]) (post := [1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q5
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h20) (.cons h29 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h21) .nil)
  have h56 : step M (eraseMark M) q22 0 = q14 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q8) (pre := [0,1]) (post := [1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q8
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h32) (.cons h49 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h33) .nil)
  have h260 : step M (eraseMark M) q90 0 = q65 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q40) (pre := [0,1]) (post := [1])
    · exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.commLoop M 1 hx) (AdjacentLoopRules.commLoop (erased M) 1 (erasedComm M 1 (by decide))) q40
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h160) (.cons h249 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h161) .nil)
  have h15 : step M (eraseMark M) q3 3 = q3 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,3,0]) (post := [0,3,0,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
      have hword : RankThreeUpper.follow 0 [0,2,0,2] = RankThreeUpper.follow 0 [2,0,2,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h7 (.cons h8 .nil)))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 .nil))))
  have h65 : step M (eraseMark M) q16 1 = q16 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,3,1,3,0]) (post := [0,3,0,1,0,3,0,1,0,3,1,0,1,0,3,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
      have hword : RankThreeUpper.follow 0 [0,2,1,2,0,1] = RankThreeUpper.follow 0 [0,2,0,1,0,1,2,0,1,0,2,0,1,0,2,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h7 (.cons h9 (.cons h19 (.cons h36 .nil)))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h19) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h1 (.cons h0 (.cons h7 (.cons h9 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) .nil))))))))))))))))
  have h344 : step M (eraseMark M) q86 0 = q104 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q5) (pre := [3,1,3,0,3]) (post := [3,0,3,0,1,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
      have hword : RankThreeUpper.follow 0 [2,1,2,0,2,0] = RankThreeUpper.follow 0 [2,1,0,2,0,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q5
    · exact (.cons h23 (.cons h45 (.cons h87 (.cons h144 (.cons h239 .nil)))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h335) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h232) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h143) (.cons h84 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h45) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h23) .nil))))))
  have h196 : step M (eraseMark M) q49 0 = q63 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q8) (pre := [3,0,3]) (post := [3,0,3,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .mark 3
      have hword : RankThreeUpper.follow 0 [2,0,2,0] = RankThreeUpper.follow 0 [0,2,0,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q8
    · exact (.cons h35 (.cons h60 (.cons h115 .nil)))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h155) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h92) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h51) (.cons h32 .nil))))
  have h292 : step M (eraseMark M) q93 0 = q73 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q49) (pre := [0,2]) (post := [2])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 1 else .tz
      have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q49
    · exact (.cons h196 (.cons h254 .nil))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h198) .nil)
  have h130 : step M (eraseMark M) q32 2 = q51 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q4) (pre := [3,2,3]) (post := [3,2,3,2])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 2 else .mark 3
      have hword : RankThreeUpper.follow 0 [2,1,2,1] = RankThreeUpper.follow 0 [1,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q4
    · exact (.cons h19 (.cons h38 (.cons h71 .nil)))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h123) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h62) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h35) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h18) .nil))))
  have h214 : step M (eraseMark M) q53 2 = q76 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q4) (pre := [3,2,3,0]) (post := [0,3,0,2,0,3,0,2,0,3,2,0,2,0,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 2 else .mark 3
      have hword : RankThreeUpper.follow 0 [2,1,2,0,1] = RankThreeUpper.follow 0 [2,0,1,0,1,2,0,1,0,2,0,1,0,2,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q4
    · exact (.cons h19 (.cons h38 (.cons h71 (.cons h128 .nil))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h204) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h123) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h120) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h114) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h60) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h35) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h32) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h26) (.cons h16 (.cons h19 (.cons h38 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h68) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h66) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h19) .nil)))))))))))))))
  have h27 : step M (eraseMark M) q6 3 = q6 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,3,0,1]) (post := [1,0,3,1,0,3,1,0,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [0,1,2,1] = RankThreeUpper.follow 0 [0,2,1,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h7 (.cons h8 (.cons h13 .nil))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h1 (.cons h0 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) .nil)))))))))
  have h67 : step M (eraseMark M) q16 3 = q16 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,3,0,0,1,3,0]) (post := [0,3,1,0,0,3,0,1,0,0,3,0,1,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [0,1,0,2,1,0,1] = RankThreeUpper.follow 0 [2,0,1,0,2,0,1,0,2,1,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h7 (.cons h8 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons h9 (.cons h19 (.cons h36 .nil)))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h19) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons h8 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h1 (.cons h0 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h0 (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) .nil))))))))))))))
  have h333 : step M (eraseMark M) q83 1 = q94 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q5) (pre := [3,0,1,3,0]) (post := [3,1,0,3,1,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [1,2,1,2] = RankThreeUpper.follow 0 [2,1,2,1] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q5
    · exact (.cons h23 (.cons h44 (.cons h81 (.cons h143 (.cons h232 .nil)))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h267) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h165) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h100) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h55) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h29) (.cons h20 .nil))))))
  have h336 : step M (eraseMark M) q94 0 = q84 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q5) (pre := [0,1,3,0,1,3]) (post := [1,0,0,3,0,1,0,0,3,1,0,3,1,0,0,1,0,0,3,0,1,0,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [2,1,2,1,0] = RankThreeUpper.follow 0 [0,2,0,1,0,2,0,2,1,2,1,0,2,0,1,0,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q5
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h20) (.cons h29 (.cons h55 (.cons h100 (.cons h165 (.cons h267 .nil))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h233) (.cons h232 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h232) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h143) (.cons h84 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h45) (.cons h44 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h44) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h23) (.cons h21 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h40) (.cons h55 (.cons h101 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h168) (.cons h168 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h101) (.cons h100 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h100) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h55) (.cons h40 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h21) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h20) (.cons h20 .nil)))))))))))))))))))))))
  have h31 : step M (eraseMark M) q7 3 = q7 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,3,0,2]) (post := [2,0,3,2,0,3,2,0,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [0,1,2,1] = RankThreeUpper.follow 0 [0,2,1,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h7 (.cons h8 (.cons h14 .nil))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h14) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h2 (.cons h0 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) .nil)))))))))
  have h195 : step M (eraseMark M) q48 3 = q48 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q4) (pre := [0,0,2,3,0,2]) (post := [2,0,3,2,0,3,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [0,2,1,2,1] = RankThreeUpper.follow 0 [0,1,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q4
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h16 (.cons h18 (.cons h35 (.cons h60 (.cons h114 .nil))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h114) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h60) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h35) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h18) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h27 (.cons h16 .nil)))))))
  have h163 : step M (eraseMark M) q40 3 = q40 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q4) (pre := [0,2,3,0,0,2]) (post := [2,0,3,2,0,0,2,0,3,2,0,3,2,0,0,3,2,0,3,0,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 0 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [2,1,0,2,1] = RankThreeUpper.follow 0 [1,0,1,2,1,0,2,1,2,1,2,0,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q4
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h26 (.cons h51 (.cons h92 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h92) (.cons h94 .nil))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h94) (.cons h92 (.cons h155 (.cons h254 (.cons h292 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h292) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h254) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h196) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h115) (.cons h114 (.cons h120 (.cons h123 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h130) (.cons h128 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h128) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h71) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h38) (.cons h36 (.cons h67 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h19) .nil)))))))))))))))))))))
  have h326 : step M (eraseMark M) q81 2 = q81 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q1) (pre := [3,1,3,2,3,1,3]) (post := [3,1,3,2,3,1,3,2])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
      have hword : RankThreeUpper.follow 0 [2,0,2,1,2,0,2,1] = RankThreeUpper.follow 0 [1,2,0,2,1,2,0,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q1
    · exact (.cons h7 (.cons h9 (.cons h19 (.cons h38 (.cons h71 (.cons h129 (.cons h219 .nil)))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h219) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h129) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h71) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h38) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h19) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h6 .nil))))))))
  have h263 : step M (eraseMark M) q65 3 = q65 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q3) (pre := [1,2,3,2,1]) (post := [1,3,2,3,2,1,3,2,3,2,1,3,1,2,3,2])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 2 else .mark 3
      have hword : RankThreeUpper.follow 0 [0,1,2,1,0,2] = RankThreeUpper.follow 0 [1,2,1,0,2,0,1,2,1,2,0,1,2,1,2,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q3
    · exact (.cons h13 (.cons h26 (.cons h51 (.cons h94 (.cons h161 .nil)))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h161) (.cons h163 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h94) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h51) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h26) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons h15 (.cons h14 (.cons h31 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h14) (.cons h13 (.cons h27 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons h14 (.cons h31 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h14) .nil))))))))))))))))
  have h125 : step M (eraseMark M) q31 1 = q31 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,2,3,1,3,0,2]) (post := [2,0,3,1,3,1,2,0,3,1,3,2,0,1,2,0,3,1,3,1])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [2,1,0,1,2,0] = RankThreeUpper.follow 0 [0,1,0,1,2,0,2,1,0,1,2,0,1,0,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h6 (.cons h7 (.cons h9 (.cons h19 (.cons h36 (.cons h66 .nil)))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h66) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h19) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h5 (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h1 (.cons h3 (.cons h2 (.cons h0 (.cons h5 (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h1 (.cons h3 (.cons h1 .nil))))))))))))))))))))
  have h91 : step M (eraseMark M) q22 3 = q22 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,2,3,1,0,2,1]) (post := [1,2,0,1,3,1,2,0,1,3,2,0,1,2,0,1])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [2,1,0,2,0,1] = RankThreeUpper.follow 0 [0,2,0,2,1,0,2,0,1,0,2,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h6 (.cons h7 (.cons h9 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h26 (.cons h49 .nil)))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h49) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h26) (.cons h16 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h5 (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h1 (.cons h3 (.cons h2 (.cons h0 (.cons h5 (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h1 .nil))))))))))))))))
  have h266 : step M (eraseMark M) q66 2 = q90 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,2,3,0,2,1,3,1,0]) (post := [1,2,0,3,2,0,1,3,1,2,0,3,2,0,1,2,0,1,3,1])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [2,1,2,0,1,0,2] = RankThreeUpper.follow 0 [0,1,0,2,0,2,1,2,0,1,0,2,1,2,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h6 (.cons h7 (.cons h8 (.cons h14 (.cons h29 (.cons h55 (.cons h101 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h168) .nil)))))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h249) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h154) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h92) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h51) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h26) (.cons h16 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h5 (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h2 (.cons h0 (.cons h5 (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h1 (.cons h3 (.cons h1 .nil))))))))))))))))))))
  have h69 : step M (eraseMark M) q17 1 = q17 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q9) (pre := [0,2,0]) (post := [2,0,1,0,2,0,1,0,2,0,1,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 1 else if i = 1 then .tx else .tz
      have hword : RankThreeUpper.follow 0 [2,1] = RankThreeUpper.follow 0 [1,2,1,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q9
    · exact (.cons h36 (.cons h66 (.cons h68 .nil)))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h38) (.cons h36 (.cons h65 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) (.cons h38 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h68) (.cons h125 (.cons h68 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h38) (.cons h36 (.cons h65 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) .nil))))))))))))
  have h142 : step M (eraseMark M) q35 2 = q35 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,1,3,2,3,0,1]) (post := [1,0,3,2,3,2,1,0,3,2,3,1,0,2,1,0,3,2,3,2])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [2,1,0,1,2,0] = RankThreeUpper.follow 0 [0,1,0,1,2,0,2,1,0,1,2,0,1,0,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h5 (.cons h7 (.cons h10 (.cons h23 (.cons h44 (.cons h81 .nil)))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h81) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h44) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h23) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h10) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h6 (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h2 (.cons h3 (.cons h1 (.cons h0 (.cons h6 (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h2 (.cons h3 (.cons h2 .nil))))))))))))))))))))
  have h234 : step M (eraseMark M) q58 2 = q58 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,1,3,2,3,0,1,3]) (post := [3,1,0,3,2,3,1,0,3,2,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,0] = RankThreeUpper.follow 0 [1,0,1,2,1,0,1,2,1] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h5 (.cons h7 (.cons h10 (.cons h23 (.cons h44 (.cons h81 (.cons h143 .nil))))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h143) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h81) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h44) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h23) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h10) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h2 (.cons h3 .nil)))))))))))
  have h378 : step M (eraseMark M) q94 2 = q94 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,1,3,2,3,0,1,3,0,1]) (post := [1,0,3,1,0,3,2,1,0,3,1,0,3,2,1,0,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [2,1,0,1,2,1,2,0] = RankThreeUpper.follow 0 [1,2,0,1,2,1,2,0,1,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h5 (.cons h7 (.cons h10 (.cons h23 (.cons h44 (.cons h81 (.cons h143 (.cons h232 (.cons h333 .nil))))))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h333) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h232) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h143) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h81) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h44) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h23) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h10) (.cons h9 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h27 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h6 (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 .nil)))))))))))))))))
  have h191 : step M (eraseMark M) q47 3 = q47 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q3) (pre := [0,1,2,3,0,1]) (post := [1,0,3,1,0,3,1,0,2,1,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tx
      have hword : RankThreeUpper.follow 0 [2,0,1,2,1] = RankThreeUpper.follow 0 [2,0,2,1,2,1,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q3
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons h9 (.cons h18 (.cons h35 (.cons h60 (.cons h113 .nil))))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h113) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h60) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h35) (.cons h33 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h56) (.cons h91 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h49) (.cons h32 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h18) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons h8 .nil)))))))))))
  have h86 : step M (eraseMark M) q21 2 = q21 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q21) (pre := [0,2,0]) (post := [])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q21
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h84) (.cons h142 (.cons h84 .nil)))
    · exact .nil
  have h334 : step M (eraseMark M) q83 2 = q83 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q21) (pre := [3,2,0,2,3,0,2,2,3,0,2,0]) (post := [3,2,2,0,3,2,0,2,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [1,0,2,1,2,0,1,2,2] = RankThreeUpper.follow 0 [1,0,2,1,2,0,1] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q21
    · exact (.cons h87 (.cons h146 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h240) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h238) (.cons h239 (.cons h344 (.cons h418 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h418) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h335) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h232) (.cons h234 (.cons h232 .nil))))))))))))
    · exact (.cons h335 (.cons h418 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h418) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h344) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h239) (.cons h238 (.cons h240 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h146) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h87) .nil)))))))))
  have h346 : step M (eraseMark M) q86 2 = q105 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q35) (pre := [3,0,2,3,0]) (post := [3,2,0,3,2,0])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [1,2,1,2] = RankThreeUpper.follow 0 [2,1,2,1] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q35
    · exact (.cons h143 (.cons h232 (.cons h334 (.cons h335 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h344) .nil)))))
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h343) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h238) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h144) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h87) (.cons h86 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h84) .nil))))))
  have h338 : step M (eraseMark M) q84 2 = q84 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q84) (pre := [0,2,0]) (post := [])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 2 else if i = 1 then .mark 3 else .tz
      have hword : RankThreeUpper.follow 0 [2,2] = RankThreeUpper.follow 0 [] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q84
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h336) (.cons h378 (.cons h336 .nil)))
    · exact .nil
  have h137 : step M (eraseMark M) q34 1 = q48 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q0) (pre := [0,1,3,0,2,0,1,3,0]) (post := [3,2,0,1,0,3,1,0,3,2,0,1,0,3,1,0,3,2,0,1,0,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
      have hword : RankThreeUpper.follow 0 [1,0,2,1,0,1] = RankThreeUpper.follow 0 [0,1,2,0,1,0,1,2,0,1,0,1,2,0] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q0
    · exact (.cons h0 (.cons h5 (.cons h7 (.cons h8 (.cons h14 (.cons h20 (.cons h21 (.cons h43 (.cons h76 .nil)))))))))
    · exact (.cons h195 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h114) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h60) (.cons h61 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h116) (.cons h191 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h113) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h60) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h35) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h18) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 (.cons h2 (.cons h0 (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 .nil))))))))))))))))))))))
  have h145 : step M (eraseMark M) q51 1 = q36 := by
    apply fill M (eraseMark M) (eraseSq M) (start := q3) (pre := [0,1,3,0,1,0,2,3,0,2,0]) (post := [2,0,3,2,0,3,1,0,2,0,3,2,0,3,1,0,2,0,3,2,0,1,0,3])
    · let triple : Fin 3 → AdjacentLoopRules.Letter := fun i => if i = 0 then .mark 3 else if i = 1 then .tx else .tz
      have hword : RankThreeUpper.follow 0 [1,0,1,2,0,2,1] = RankThreeUpper.follow 0 [0,1,2,0,2,1,0,2,0,2,1,0,2,0,2] := by decide +kernel
      exact loop M (eraseMark M) (eraseSq M) (AdjacentLoopRules.tripleLoop M hx hz triple _ _ hword) (AdjacentLoopRules.tripleLoop (erased M) (erasedComm M 1 (by decide)) (erasedComm M 2 (by decide)) triple _ _ hword) q3
    · exact (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons h9 (.cons h19 (.cons h36 (.cons h65 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h36) (.cons h38 (.cons h71 (.cons h128 (.cons h214 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h204) .nil)))))))))))
    · exact (.cons h146 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h240) (.cons h343 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h346) (.cons h344 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h335) (.cons h333 (.cons h336 (.cons h338 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h336) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h267) (.cons h266 (.cons h260 (.cons h263 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h161) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h160) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h154) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h92) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h51) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h26) (.cons h16 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons h8 (.cons h15 .nil))))))))))))))))))))))))
  constructor
  · apply unchanged_of_closed M (eraseMark M) (eraseSq M)
    have path : Path M (eraseMark M) q0 [1,0,3,1,0,3,2,0,1,0,3,1,0,3,2,0,3,1,0,3,1,0,3,2,0,1,0,3,1,0,3,2,0,3] q0 := (.cons h1 (.cons h0 (.cons h7 (.cons h9 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h27 (.cons h26 (.cons h32 (.cons h33 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h56) (.cons h91 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h49) (.cons h32 (.cons h35 (.cons h62 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h120) (.cons h195 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h137) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h76) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h43) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h21) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h20) (.cons h31 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h14) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons h9 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h16) (.cons h27 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h13) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h8) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h6 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h3 .nil))))))))))))))))))))))))))))))))))
    exact path.walk_eq
  · apply unchanged_of_closed M (eraseMark M) (eraseSq M)
    have path : Path M (eraseMark M) q0 [0,3,2,3,1,3,1,2,3,1,3,1,3,2,3,1,3,1,2,3,1,3,1,0,1,3,1,3,2,1,3,1,3,2,3,1,3,1,3,2,1,3,1,3,2,3] q0 := (.cons h0 (.cons h7 (.cons h10 (.cons h23 (.cons h45 (.cons h87 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h145) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h130) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h71) (.cons h69 (.cons h71 (.cons h129 (.cons h219 (.cons h326 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h219) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h129) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h71) (.cons h69 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h38) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h19) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h9) (.cons (reverseEdge M (eraseMark M) (eraseSq M) h7) (.cons h5 (.cons (reverseEdge M (eraseMark M) (eraseSq M) h0) (.cons h1 (.cons h3 (.cons h1 (.cons h3 (.cons h2 (.cons h1 (.cons h3 (.cons h1 (.cons h3 (.cons h2 (.cons h3 (.cons h1 (.cons h3 (.cons h1 (.cons h3 (.cons h2 (.cons h1 (.cons h3 (.cons h1 (.cons h3 (.cons h2 (.cons h3 .nil))))))))))))))))))))))))))))))))))))))))))))))
    exact path.walk_eq

theorem word_eq (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    CayleyRelators.value M short = CayleyRelators.value (erased M) short :=
  (two_walks M hx hz).1


theorem guard_eq (M : Model 4 A)
    (hx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (hz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    CayleyRelators.value M guardShort = CayleyRelators.value (erased M) guardShort :=
  (two_walks M hx hz).2

end UniversalInvolutionGroup.BalancedTrace
