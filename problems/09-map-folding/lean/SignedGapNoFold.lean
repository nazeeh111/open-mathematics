import OrderCNF
import SignedGapWitness

/-!
A selected-clause LRAT certificate for the 3 × 13 signed LP strip counterexample.
The recipes and reverse unit propagation steps are the dependencies of the empty
clause in a CaDiCaL proof for `OrderCNF.generate`. The kernel checks the selected
formula and the propagation steps by reduction against `SignedGapWitness.assignment`.
-/

namespace MapFolding.SignedGapNoFold

open Std.Sat OrderCNF

private def recipes : List (ClauseRecipe 13) := [
   .cycle (0, 0) (1, 0) (0, 1) true,
   .cycle (0, 1) (1, 1) (0, 2) false,
   .cycle (0, 1) (1, 3) (2, 9) true,
   .cycle (0, 2) (0, 3) (2, 3) false,
   .cycle (0, 2) (1, 4) (2, 4) true,
   .cycle (0, 2) (1, 4) (2, 10) false,
   .cycle (0, 2) (2, 4) (2, 6) false,
   .cycle (0, 2) (2, 4) (2, 8) false,
   .cycle (0, 3) (0, 4) (0, 5) true,
   .cycle (0, 3) (0, 4) (2, 4) true,
   .cycle (0, 3) (0, 5) (2, 6) true,
   .cycle (0, 3) (0, 5) (2, 10) true,
   .cycle (0, 3) (0, 6) (2, 7) false,
   .cycle (0, 3) (1, 3) (0, 4) false,
   .cycle (0, 3) (1, 3) (2, 3) false,
   .cycle (0, 3) (1, 6) (2, 7) false,
   .cycle (0, 3) (2, 6) (2, 10) true,
   .cycle (0, 3) (2, 9) (2, 11) false,
   .cycle (0, 4) (0, 5) (1, 5) true,
   .cycle (0, 4) (0, 5) (2, 10) true,
   .cycle (0, 4) (1, 4) (2, 4) true,
   .cycle (0, 4) (1, 7) (2, 12) true,
   .cycle (0, 4) (2, 5) (0, 6) false,
   .cycle (0, 4) (2, 7) (2, 11) false,
   .cycle (0, 4) (2, 8) (2, 12) true,
   .cycle (0, 5) (0, 6) (1, 6) false,
   .cycle (0, 5) (0, 6) (2, 9) false,
   .cycle (0, 5) (1, 5) (0, 6) true,
   .cycle (0, 5) (1, 5) (1, 6) true,
   .cycle (0, 5) (1, 6) (1, 7) false,
   .cycle (0, 5) (1, 7) (2, 7) false,
   .cycle (0, 5) (2, 7) (2, 8) false,
   .cycle (0, 5) (2, 8) (2, 11) false,
   .cycle (0, 6) (1, 6) (1, 7) false,
   .cycle (0, 6) (1, 7) (2, 7) false,
   .cycle (0, 6) (2, 7) (2, 8) false,
   .cycle (0, 7) (0, 8) (0, 9) true,
   .cycle (0, 7) (0, 9) (2, 9) true,
   .cycle (0, 7) (2, 9) (2, 10) true,
   .cycle (0, 8) (0, 9) (1, 12) true,
   .cycle (0, 8) (1, 8) (0, 9) false,
   .cycle (0, 8) (1, 8) (2, 8) false,
   .cycle (0, 8) (1, 12) (2, 12) true,
   .cycle (0, 8) (2, 8) (0, 9) false,
   .cycle (0, 9) (0, 10) (1, 10) false,
   .cycle (0, 9) (1, 9) (2, 9) true,
   .cycle (0, 9) (1, 10) (1, 11) false,
   .cycle (0, 9) (1, 11) (2, 11) false,
   .cycle (0, 9) (2, 9) (1, 10) true,
   .cycle (0, 9) (2, 9) (2, 10) true,
   .cycle (0, 10) (0, 11) (0, 12) true,
   .cycle (0, 10) (0, 12) (1, 12) true,
   .cycle (0, 10) (1, 10) (1, 11) false,
   .cycle (1, 0) (0, 1) (1, 3) false,
   .cycle (1, 0) (0, 1) (2, 3) false,
   .cycle (1, 0) (0, 1) (2, 9) false,
   .cycle (1, 1) (0, 2) (2, 4) true,
   .cycle (1, 1) (0, 2) (2, 10) true,
   .cycle (1, 1) (1, 4) (2, 8) false,
   .cycle (1, 1) (2, 1) (2, 2) false,
   .cycle (1, 2) (1, 3) (1, 6) true,
   .cycle (1, 2) (1, 6) (2, 9) true,
   .cycle (1, 2) (2, 2) (2, 3) true,
   .cycle (1, 3) (0, 4) (0, 5) true,
   .cycle (1, 3) (0, 5) (1, 5) true,
   .cycle (1, 3) (1, 6) (2, 9) true,
   .cycle (1, 4) (0, 5) (1, 5) true,
   .cycle (1, 4) (0, 6) (2, 9) false,
   .cycle (1, 4) (1, 5) (0, 6) false,
   .cycle (1, 4) (1, 5) (1, 6) false,
   .cycle (1, 4) (1, 5) (2, 5) false,
   .cycle (1, 4) (1, 6) (1, 7) false,
   .cycle (1, 4) (1, 7) (2, 7) false,
   .cycle (1, 4) (2, 4) (0, 5) true,
   .cycle (1, 4) (2, 4) (0, 6) true,
   .cycle (1, 4) (2, 4) (1, 6) true,
   .cycle (1, 4) (2, 4) (2, 5) true,
   .cycle (1, 4) (2, 7) (2, 8) false,
   .cycle (1, 6) (0, 7) (1, 7) true,
   .cycle (1, 6) (1, 7) (2, 7) false,
   .cycle (1, 6) (2, 6) (0, 7) true,
   .cycle (1, 7) (0, 8) (1, 8) false,
   .cycle (1, 7) (0, 9) (1, 12) true,
   .cycle (1, 7) (1, 8) (0, 9) true,
   .cycle (1, 7) (1, 8) (2, 9) true,
   .cycle (1, 7) (1, 12) (2, 12) true,
   .cycle (1, 7) (2, 7) (0, 8) false,
   .cycle (1, 7) (2, 7) (1, 8) false,
   .cycle (1, 7) (2, 7) (2, 8) false,
   .cycle (1, 8) (0, 9) (2, 9) true,
   .cycle (1, 10) (1, 11) (2, 11) false,
   .cycle (2, 4) (1, 6) (2, 7) false,
   .cycle (2, 4) (2, 5) (2, 6) false,
   .cycle (2, 4) (2, 7) (2, 8) false,
   .cycle (2, 5) (2, 6) (0, 7) false,
   .cycle (2, 6) (2, 9) (2, 10) true,
   .cycle (2, 7) (1, 8) (2, 9) true,
   .cycle (2, 7) (2, 8) (2, 11) false,
   .cycle (2, 8) (0, 9) (1, 12) true,
   .cycle (2, 8) (1, 12) (2, 12) true,
   .cycle (2, 9) (1, 10) (2, 11) false,
   .direction (.inl (0, 0)),
   .direction (.inl (0, 1)),
   .direction (.inl (0, 3)),
   .direction (.inl (0, 4)),
   .direction (.inl (0, 5)),
   .direction (.inl (0, 6)),
   .direction (.inl (0, 7)),
   .direction (.inl (0, 8)),
   .direction (.inl (0, 9)),
   .direction (.inl (0, 10)),
   .direction (.inl (0, 12)),
   .direction (.inl (1, 1)),
   .direction (.inl (1, 2)),
   .direction (.inl (1, 3)),
   .direction (.inl (1, 4)),
   .direction (.inl (1, 5)),
   .direction (.inl (1, 6)),
   .direction (.inl (1, 7)),
   .direction (.inl (1, 8)),
   .direction (.inl (1, 9)),
   .direction (.inl (1, 11)),
   .direction (.inl (1, 12)),
   .direction (.inr (0, 0)),
   .direction (.inr (0, 1)),
   .direction (.inr (0, 2)),
   .direction (.inr (0, 3)),
   .direction (.inr (0, 4)),
   .direction (.inr (0, 5)),
   .direction (.inr (0, 7)),
   .direction (.inr (0, 8)),
   .direction (.inr (0, 9)),
   .direction (.inr (0, 10)),
   .direction (.inr (0, 11)),
   .direction (.inr (1, 1)),
   .direction (.inr (1, 2)),
   .direction (.inr (1, 4)),
   .direction (.inr (1, 6)),
   .direction (.inr (1, 7)),
   .direction (.inr (1, 10)),
   .direction (.inr (2, 1)),
   .direction (.inr (2, 2)),
   .direction (.inr (2, 5)),
   .direction (.inr (2, 7)),
   .direction (.inr (2, 9)),
   .noCross (.inr (0, 2)) (.inr (2, 4)),
   .noCross (.inr (0, 2)) (.inr (2, 6)),
   .noCross (.inr (0, 2)) (.inr (2, 10)),
   .noCross (.inr (0, 3)) (.inr (2, 5)),
   .noCross (.inr (0, 3)) (.inr (2, 7)),
   .noCross (.inr (0, 4)) (.inr (1, 6)),
   .noCross (.inr (0, 4)) (.inr (2, 8)),
   .noCross (.inr (0, 5)) (.inr (0, 3)),
   .noCross (.inr (0, 5)) (.inr (2, 9)),
   .noCross (.inr (0, 6)) (.inr (2, 6)),
   .noCross (.inr (0, 6)) (.inr (2, 10)),
   .noCross (.inr (0, 7)) (.inr (2, 7)),
   .noCross (.inr (0, 9)) (.inr (1, 11)),
   .noCross (.inr (1, 0)) (.inr (1, 2)),
   .noCross (.inr (1, 0)) (.inr (2, 2)),
   .noCross (.inr (1, 0)) (.inr (2, 8)),
   .noCross (.inr (1, 3)) (.inr (1, 1)),
   .noCross (.inr (1, 3)) (.inr (1, 5)),
   .noCross (.inr (1, 5)) (.inr (0, 3)),
   .noCross (.inr (1, 6)) (.inr (2, 8)),
   .noCross (.inr (2, 3)) (.inr (0, 1)),
   .noCross (.inr (2, 3)) (.inr (1, 1)),
   .noCross (.inr (2, 4)) (.inr (0, 4)),
   .noCross (.inr (2, 4)) (.inr (0, 6)),
   .noCross (.inr (2, 5)) (.inr (0, 5)),
   .noCross (.inr (2, 6)) (.inr (0, 4)),
   .noCross (.inr (2, 6)) (.inr (2, 8)),
   .noCross (.inr (2, 8)) (.inr (0, 2)),
   .noCross (.inr (2, 8)) (.inr (0, 6)),
   .noCross (.inr (2, 9)) (.inr (0, 1)),
   .noCross (.inr (2, 9)) (.inr (0, 3)),
   .noCross (.inr (2, 9)) (.inr (1, 1)),
   .noCross (.inr (2, 9)) (.inr (1, 3)),
   .noCross (.inr (2, 10)) (.inr (0, 4)),
   .noCross (.inr (2, 10)) (.inr (0, 8)),
   .noCross (.inr (2, 10)) (.inr (2, 8)),
   .noCross (.inr (2, 11)) (.inr (0, 3)),
   .noCross (.inr (2, 11)) (.inr (0, 7))]

-- Each hint is a zero-based offset into the current database, newest clause first.
private def actions : List (List Int × List Nat) := [
   ([363], [68, 79, 168]),
   ([-483], [68, 79, 163]),
   ([963], [65, 76, 143]),
   ([-1083], [65, 76, 140]),
   ([43], [63, 85, 186]),
   ([-163], [63, 85, 186]),
   ([246], [63, 5, 185]),
   ([-403], [63, 86, 176]),
   ([-366], [64, 6, 181]),
   ([-367], [64, 65, 183]),
   ([-406], [65, 2, 129]),
   ([-485], [66, 88, 175]),
   ([-407], [1, 89, 130]),
   ([605], [67, 89, 170]),
   ([643], [68, 91, 169]),
   ([644], [1, 92, 169]),
   ([-847], [68, 69, 162]),
   ([-1003], [69, 91, 159]),
   ([-1042], [70, 15, 157]),
   ([-849], [2, 15, 164]),
   ([-1005], [2, 16, 113]),
   ([1085], [72, 93, 159]),
   ([1163], [0, 18, 156]),
   ([-1207], [72, 73, 155]),
   ([-1208], [0, 95, 155]),
   ([523], [71, 102, 141]),
   ([526], [72, 11, 140]),
   ([527], [73, 11, 140]),
   ([525], [74, 94, 140]),
   ([562], [3, 96, 138]),
   ([565], [3, 97, 138]),
   ([566], [3, 98, 138]),
   ([564], [3, 99, 138]),
   ([608], [78, 19, 186]),
   ([725], [79, 110, 183]),
   ([530], [80, 7, 146]),
   ([763], [81, 111, 140]),
   ([765], [82, 101, 140]),
   ([609], [4, 102, 190]),
   ([726], [4, 103, 187]),
   ([531], [4, 104, 150]),
   ([802], [4, 106, 143]),
   ([570], [4, 10, 133]),
   ([-883], [87, 117, 144]),
   ([-923], [88, 108, 139]),
   ([-886], [89, 27, 144]),
   ([-888], [90, 25, 144]),
   ([-922], [3, 111, 143]),
   ([-927], [3, 27, 134]),
   ([1088], [92, 27, 185]),
   ([1205], [93, 122, 180]),
   ([1245], [94, 112, 143]),
   ([1089], [2, 113, 187]),
   ([1167], [1, 30, 135]),
   ([165], [96, 124, 177]),
   ([-285], [96, 124, 175]),
   ([567], [96, 23, 146]),
   ([685], [97, 15, 145]),
   ([612], [97, 19, 209]),
   ([729], [98, 19, 206]),
   ([534], [99, 19, 165]),
   ([885], [100, 125, 155]),
   ([573], [101, 19, 151]),
   ([-852], [101, 43, 207]),
   ([-1086], [102, 60, 197]),
   ([-249, -369], [56, 102]),
   ([488, -491], [52, 98]),
   ([-487, 370], [122, 97]),
   ([-723, -843], [26, 96]),
   ([-735, -855], [5, 96]),
   ([843, -846], [22, 96]),
   ([-1091], [46, 20, 96]),
   ([-974], [0, 124, 215]),
   ([-896], [1, 27, 173]),
   ([-1052], [2, 55, 158]),
   ([-975], [2, 135, 215]),
   ([-897], [2, 136, 173]),
   ([-1053], [2, 137, 160]),
   ([-50, 167], [126, 102]),
   ([-51, 168], [24, 102]),
   ([170, -167], [127, 101]),
   ([-410], [127, 68, 101]),
   ([-293], [0, 129, 204]),
   ([-488, 371], [71, 102]),
   ([-771], [37, 22, 102]),
   ([-303], [0, 2, 206]),
   ([-420], [1, 4, 203]),
   ([249, 129], [80, 104]),
   ([171, -168], [32, 104]),
   ([-603, 486], [59, 104]),
   ([682], [59, 32, 104]),
   ([606, 492], [52, 103]),
   ([-810], [43, 131, 103]),
   ([-813], [0, 131, 180]),
   ([732, 846], [34, 103]),
   ([189, -186], [9, 101]),
   ([540, -537], [9, 101]),
   ([972], [32, 44, 100]),
   ([1050], [136, 44, 100]),
   ([621], [0, 40, 249]),
   ([933], [1, 139, 185]),
   ([855], [25, 3, 101]),
   ([-735], [0, 32]),
   ([249], [97, 98, 229, 15, 14, 231, 23]),
   ([248], [0, 171, 282]),
   ([255], [1, 48, 281]),
   ([-369], [2, 40]),
   ([-486], [16, 67, 1, 0, 267, 39, 277, 143, 141]),
   ([261], [4, 45, 283]),
   ([-603], [1, 19]),
   ([-732], [164, 83, 7, 100, 165, 10, 5, 56, 32, 266, 225, 139, 13, 281, 273, 114, 287, 145, 275, 111, 117, 268, 141]),
   ([846], [0, 16]),
   ([843], [0, 41]),
   ([-723], [0, 44]),
   ([-606], [0, 4, 127]),
   ([-372], [0, 105, 287]),
   ([492], [1, 24]),
   ([-375], [1, 11, 153]),
   ([-384], [2, 24, 284]),
   ([504], [2, 18, 278]),
   ([-371], [2, 82, 287]),
   ([-378], [3, 4, 154]),
   ([-488], [1, 38]),
   ([264], [1, 14, 133]),
   ([-491], [1, 57]),
   ([-507], [0, 48, 286]),
   ([387], [0, 6, 127]),
   ([-267], [0, 8, 162]),
   ([-189], [0, 122, 253]),
   ([147], [1, 5, 137]),
   ([-186], [1, 34]),
   ([128], [1, 44, 311]),
   ([69], [2, 127, 259]),
   ([50], [1, 128, 262]),
   ([-183], [1, 3, 156]),
   ([167], [1, 56]),
   ([-170], [1, 75, 260]),
   ([], [0, 1, 56])]

private def agrees (a : Nat → Bool) (l : Literal Nat) : Bool := a l.1 == l.2

private def flip (l : Literal Nat) : Literal Nat := (l.1, !l.2)

private def rup (db : CNF Nat) (knownFalse : CNF.Clause Nat) : List Nat → Bool
  | [] => false
  | id :: rest =>
    match db[id]? with
    | none => false
    | some c =>
      match c.filter (fun l => !knownFalse.contains l) with
      | [] => true
      | [l] => rup db (flip l :: knownFalse) rest
      | _ => false

private theorem rup_sound (a : Nat → Bool) (db : CNF Nat) (knownFalse : CNF.Clause Nat)
    (hints : List Nat) (sat : ∀ c ∈ db, c.eval a = true)
    (falses : ∀ l ∈ knownFalse, agrees a l = false) :
    rup db knownFalse hints = true → False := by
  induction hints generalizing knownFalse with
  | nil => simp [rup]
  | cons id rest ih =>
    intro step
    unfold rup at step
    split at step
    next => contradiction
    next c hc =>
      have ⟨l, hl, agreesTrue⟩ := List.any_eq_true.mp (sat c (List.mem_of_getElem? hc))
      have present : l ∈ c.filter (fun l => !knownFalse.contains l) := by
        apply List.mem_filter.mpr
        refine ⟨hl, ?_⟩
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        intro hf
        have := falses l hf
        unfold agrees at this
        simp_all
      split at step
      next he => rw [he] at present; exact List.not_mem_nil present
      next singleton he =>
        have eql : l = singleton := by rw [he] at present; exact List.mem_singleton.mp present
        subst singleton
        apply ih (flip l :: knownFalse) _ step
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · subst x
          rcases l with ⟨i, sign⟩
          cases sign <;> simp_all [agrees, flip]
        · exact falses _ h
      next => contradiction

private def fromDimacs (l : Int) : Literal Nat := (l.natAbs - 1, l > 0)

/-- Check a sequence of reverse-unit-propagation steps, ending with an empty clause. -/
private def checkRup (db : CNF Nat) : List (List Int × List Nat) → Bool
  | [] => false
  | (clause, hints) :: rest =>
    let c := clause.map fromDimacs
    rup db c hints && (c.isEmpty || checkRup (c :: db) rest)

private theorem checkRup_sound (a : Nat → Bool) (db : CNF Nat)
    (steps : List (List Int × List Nat)) (sat : ∀ c ∈ db, c.eval a = true) :
    checkRup db steps = true → False := by
  induction steps generalizing db with
  | nil => simp [checkRup]
  | cons step steps ih =>
    rcases step with ⟨clause, hints⟩
    intro h
    simp only [checkRup, Bool.and_eq_true, Bool.or_eq_true] at h
    have cSat : CNF.Clause.eval a (clause.map fromDimacs) = true := by
      cases he : CNF.Clause.eval a (clause.map fromDimacs) with
      | true => rfl
      | false =>
        exfalso
        apply rup_sound a db (clause.map fromDimacs) hints sat _ h.1
        intro l hl
        cases hv : agrees a l with
        | false => rfl
        | true =>
          have : CNF.Clause.eval a (clause.map fromDimacs) = true :=
            List.any_eq_true.mpr ⟨l, hl, hv⟩
          simp_all
    rcases h.2 with empty | next
    · rw [List.isEmpty_iff] at empty
      simp [empty] at cSat
    · apply ih _ _ next
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact cSat
      · exact sat _ hc

private theorem checkRup_unsat (f : CNF Nat) (steps)
    (h : checkRup f.reverse steps = true) : f.Unsat := by
  intro a
  cases he : CNF.eval a f with
  | false => rfl
  | true =>
    exfalso
    apply checkRup_sound a _ steps _ h
    intro c hc
    exact List.all_eq_true.mp he c (List.mem_reverse.mp hc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
/-- This exact physical 3 × 13 grid has no valid stack. -/
theorem no_fold : ¬ ∃ below, ValidStack SignedGapWitness.assignment below := by
  apply selected_unsat_no_valid_stack SignedGapWitness.assignment recipes
  apply checkRup_unsat _ actions
  rfl

open SignedGapWitness in
/-- The same physical assignment passes the relaxation and the compatible strip test. -/
theorem decision_counterexample :
    HalfIntegralWitness assignment twice ∧
    ValidRestriction assignment upperRank 2 ∧
    ValidRestriction assignment lowerRank 0 ∧
    (∀ a b : Fin 13,
      (upperRank (1, a) < upperRank (1, b)) ↔ (lowerRank (1, a) < lowerRank (1, b))) ∧
    ¬ ∃ below, ValidStack assignment below :=
  ⟨lp_feasible, upper_strip_valid, lower_strip_valid, same_middle, no_fold⟩

end MapFolding.SignedGapNoFold
