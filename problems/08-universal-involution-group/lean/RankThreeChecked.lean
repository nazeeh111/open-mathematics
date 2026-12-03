import CayleyTableUpper
import RankThreeData

namespace UniversalInvolutionGroup.RankThreeUpper
open CayleyTableUpper CayleyPaths RankThreeData

private def selected (u : Nat) (s : Fin 3) : Option Loop :=
  match justifications (3 * u + s.val) with
  | 0 => none
  | i + 1 => loops[i]?

private def selectTail (u : Nat) (s : Fin 3) : Option (List (Fin 3)) := do
  let r ← selected u s
  if s = r.first then some r.tail else none

def table : Table 3 where
  count := 2048
  next u s := neighbors (3 * u + s.val)
  rep := representatives
  height u s := heights (3 * u + s.val)
  rule := selectTail

theorem sound (M : Model 3 A) : RulesSound M table := by
  intro u s tail _ hr
  change selectTail u s = some tail at hr
  cases he : selected u s with
  | none => simp [selectTail, he] at hr
  | some r =>
    by_cases hs : s = r.first
    · subst s
      simp [selectTail, he] at hr
      subst tail
      exact CayleyRelators.relator M _ _ _ _ _ r.valid
    · simp [selectTail, he, hs] at hr

def rowOK (u : Nat) : Bool :=
  checkEdge table u 0 && checkEdge table u 1 && checkEdge table u 2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem certificate : (List.range 2048).all rowOK = true := by decide +kernel

end UniversalInvolutionGroup.RankThreeUpper
