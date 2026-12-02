import Lean

namespace DecisionTreeLearning.CertificateSearch

/-- A finite deterministic membership-query protocol with terminal output. -/
inductive Protocol (Point Output : Type) where
  | stop (output : Output)
  | ask (point : Point) (negative positive : Protocol Point Output)

def Protocol.run (oracle : Point → Bool) : Protocol Point Output → Output
  | .stop output => output
  | .ask point negative positive =>
    if oracle point then positive.run oracle else negative.run oracle

def Protocol.negativeTrace : Protocol Point Output → List Point
  | .stop _ => []
  | .ask point negative _ => point :: negative.negativeTrace

def spike [DecidableEq Point] (target point : Point) : Bool :=
  decide (point = target)

theorem Protocol.run_eq_negative_of_not_mem [DecidableEq Point]
    (protocol : Protocol Point Output) (target : Point)
    (missed : target ∉ protocol.negativeTrace) :
    protocol.run (spike target) = protocol.run (fun _ => false) := by
  induction protocol with
  | stop _ => rfl
  | ask point negative positive ihNeg _ =>
    have different : point ≠ target := by
      intro same
      exact missed (by simp [Protocol.negativeTrace, same])
    have tailMissed : target ∉ negative.negativeTrace := by
      intro present
      exact missed (by simp [Protocol.negativeTrace, present])
    simpa [Protocol.run, spike, different] using ihNeg tailMissed

/-- A region enumerates its points and carries a Boolean label.
The argument allows arbitrary finite regions, including subcubes. -/
abbrev Region (Point : Type) := List Point × Bool

def covers [BEq Point] (regions : List (Region Point)) (point : Point) : Bool :=
  regions.any (fun region => region.1.contains point)

def exactFor [DecidableEq Point]
    (target : Point) (regions : List (Region Point)) : Bool :=
  regions.all (fun region => region.1.all (fun point => spike target point == region.2))

def succeeds [BEq Point] [DecidableEq Point] (domain : List Point) (minCovered : Nat)
    (protocol : Protocol Point (List (Region Point))) (target : Point) : Bool :=
  let output := protocol.run (spike target)
  decide (minCovered ≤ (domain.filter (covers output)).length) && exactFor target output

private theorem length_le_of_subset [DecidableEq Point]
    (small large : List Point) (nodup : small.Nodup) (subset : small ⊆ large) :
    small.length ≤ large.length := by
  induction small generalizing large with
  | nil => simp
  | cons head tail ih =>
    have headMem := subset (List.mem_cons_self (a := head) (l := tail))
    have hTail := List.nodup_cons.mp nodup
    have subsetErase : tail ⊆ large.erase head := by
      intro point present
      have different : point ≠ head := fun equality => hTail.1 (equality ▸ present)
      exact (List.mem_erase_of_ne different).2 (subset (List.mem_cons_of_mem _ present))
    have bound := ih _ hTail.2 subsetErase
    rw [List.length_erase_of_mem headMem] at bound
    have nonempty : 0 < large.length := List.length_pos_of_mem headMem
    simp only [List.length_cons]
    omega

/-- The successful spike locations consist of at most one per query on the
all-negative transcript, plus at most the uncovered budget or one further
location. The exceptional one allows a positive region in the output. -/
theorem success_count_le [DecidableEq Point]
    (domain : List Point) (unique : domain.Nodup) (minCovered : Nat)
    (protocol : Protocol Point (List (Region Point))) :
    (domain.filter (succeeds domain minCovered protocol)).length ≤
      protocol.negativeTrace.length + max (domain.length - minCovered) 1 := by
  classical
  let output := protocol.run (fun _ => false)
  let winners := domain.filter (succeeds domain minCovered protocol)
  have winUnique : winners.Nodup := List.Pairwise.sublist List.filter_sublist unique
  have getWin {target : Point} (present : target ∈ winners)
      (missed : target ∉ protocol.negativeTrace) :
      target ∈ domain ∧
        minCovered ≤ (domain.filter (covers output)).length ∧ exactFor target output = true := by
    have parts := List.mem_filter.mp present
    refine ⟨parts.1, ?_⟩
    simpa [succeeds, output, protocol.run_eq_negative_of_not_mem target missed] using parts.2
  by_cases hasPositive : ∃ region ∈ output, region.2 = true ∧ ∃ point, point ∈ region.1
  · obtain ⟨region, listed, label, point, inside⟩ := hasPositive
    have winnerSubset : winners ⊆ protocol.negativeTrace ++ [point] := by
      intro target present
      by_cases hit : target ∈ protocol.negativeTrace
      · simp [hit]
      · have exactness := (getWin present hit).2.2
        have allPoints := (List.all_eq_true.mp exactness) region listed
        have value := (List.all_eq_true.mp allPoints) point inside
        have identify : point = target := by simpa [spike, label] using value
        simp [identify]
    have bound := length_le_of_subset _ _ winUnique winnerSubset
    simpa using Nat.le_trans bound
      (by simp only [List.length_append, List.length_singleton]
          exact Nat.add_le_add_left (Nat.le_max_right _ _) _)
  · by_cases enough : minCovered ≤ (domain.filter (covers output)).length
    · let omitted := domain.filter (fun point => decide (¬covers output point = true))
      have winnerSubset : winners ⊆ protocol.negativeTrace ++ omitted := by
        intro target present
        by_cases hit : target ∈ protocol.negativeTrace
        · simp [hit]
        · obtain ⟨inDomain, _, exactness⟩ := getWin present hit
          have uncovered : covers output target = false := by
            cases covered : covers output target with
            | false => rfl
            | true =>
              obtain ⟨region, listed, inside⟩ := List.any_eq_true.mp covered
              have inRegion : target ∈ region.1 := by simpa using inside
              have allPoints := (List.all_eq_true.mp exactness) region listed
              have value := (List.all_eq_true.mp allPoints) target inRegion
              have positive : region.2 = true := by simpa [spike] using value.symm
              exact False.elim (hasPositive ⟨region, listed, positive, target, inRegion⟩)
          simp [omitted, inDomain, uncovered]
      have partition : domain.length = (domain.filter (covers output)).length + omitted.length := by
        simpa only [List.countP_eq_length_filter, omitted] using
          (List.length_eq_countP_add_countP (l := domain) (covers output))
      have omittedBound : omitted.length ≤ domain.length - minCovered := by omega
      have bound := length_le_of_subset _ _ winUnique winnerSubset
      rw [List.length_append] at bound
      exact Nat.le_trans bound (Nat.add_le_add_left (Nat.le_trans omittedBound (Nat.le_max_left _ _)) _)
    · have winnerSubset : winners ⊆ protocol.negativeTrace := by
        intro target present
        by_cases hit : target ∈ protocol.negativeTrace
        · exact hit
        · exact False.elim (enough (getWin present hit).2.1)
      have bound := length_le_of_subset _ _ winUnique winnerSubset
      exact Nat.le_trans bound (Nat.le_add_right _ _)

private def threePointCover : Protocol Nat (List (Region Nat)) :=
  .ask 0 (.stop [([0, 1, 2], false)]) (.stop [([0], true), ([1, 2], false)])

example : ([0, 1, 2, 3].filter (succeeds [0, 1, 2, 3] 3 threePointCover)) = [0, 3] :=
  by decide

private def fullCover : Protocol Nat (List (Region Nat)) :=
  .stop [([2], true), ([0, 1, 3], false)]

example : ([0, 1, 2, 3].filter (succeeds [0, 1, 2, 3] 4 fullCover)) = [2] :=
  by decide

#print axioms success_count_le

end DecisionTreeLearning.CertificateSearch
