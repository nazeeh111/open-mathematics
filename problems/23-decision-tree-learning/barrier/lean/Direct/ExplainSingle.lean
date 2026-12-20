import Direct.ExplainScan

/-! An ideal scan needs just one pass over the raw variables. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  [Field K] {p : Finset I → Finset J → K} {t : ℕ}

/-- Process each raw variable once. The ideal oracle says whether
there is a nonzero raw coefficient above its argument. -/
def scan (test : Finset I → Prop) (S : Finset I) : List I → Finset I
  | [] => S
  | i :: rest => scan test (if test (insert i S) then insert i S else S) rest

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem live.scan_spec (L : List I) {S : Finset I} (ok : live p S) :
    S ⊆ scan (live p) S L ∧ live p (scan (live p) S L) ∧
    ∀ i ∈ L, i ∉ scan (live p) S L → ¬live p (insert i (scan (live p) S L)) := by
  induction L generalizing S with
  | nil => exact ⟨Subset.rfl,ok,by simp⟩
  | cons i L ih =>
    rw [scan]
    split_ifs with ans
    · obtain ⟨sub,z,stop⟩ := ih ans
      refine ⟨(subset_insert _ _).trans sub,z,?_⟩
      intro j hj miss
      rcases List.mem_cons.mp hj with rfl | h
      · exact (miss (sub (mem_insert_self _ _))).elim
      exact stop j h miss
    obtain ⟨sub,z,stop⟩ := ih ok
    refine ⟨sub,z,?_⟩
    intro j hj miss
    rcases List.mem_cons.mp hj with rfl | h
    · rintro ⟨U,hU,hz⟩
      exact ans ⟨U,(insert_subset_insert _ sub).trans hU,hz⟩
    exact stop j h miss

/-- A single scan extracts one of the witnesses used in the bound. -/
theorem get_top (low : totalBelow t p) (ne : ∃ X Z, p X Z ≠ 0) :
    let S := scan (live p) ∅ univ.toList
    ∃ T, Top p S T ∧ S.card + T.card < t := by
  obtain ⟨X,Z,nz⟩ := ne
  obtain ⟨U,ok⟩ := choose_monomial (fun A => p A Z) ⟨X,nz⟩
  have start : live p ∅ := ⟨U,empty_subset _,Z,ok.1⟩
  obtain ⟨_,done,stop⟩ := start.scan_spec univ.toList
  exact done.terminal low (fun i => stop i (by simp))

end Direct.Explain
