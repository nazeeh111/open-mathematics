import EightRows
import XorUpper

/-! A lower bound of 268 stable matchings in the strict ranking model. -/

namespace IrvingLeather.EightProof
open StableMarriage IrvingLeather.Eight
set_option maxRecDepth 32000
set_option maxHeartbeats 0

abbrev Row := {a : List Nat // a ∈ rows}

lemma checked (r : Row) :
    writeRow (readRow r.val) = r.val ∧ ∀ i j, testsFor (readRow r.val) i j := by
  have h : checks r.val = true := List.all_eq_true.mp finiteRows.2.2 _ r.property
  unfold checks at h
  obtain ⟨roundtrip,ok⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨eq_of_beq roundtrip,fun i j => ?_⟩
  have good := List.all_eq_true.mp ok i (member i)
  exact of_decide_eq_true (List.all_eq_true.mp good j (member j))

noncomputable def matching (r : Row) : Matching 8 :=
  ranks (readRow r.val) fun {i j} => ((checked r).2 i j).1

theorem strictStable (r : Row) : IsStable xorProfile (matching r) := by
  intro i w
  obtain ⟨j,rfl⟩ := (matching r).surjective w
  intro block
  have h := block.2
  rw [Equiv.symm_apply_apply] at h
  exact ((checked r).2 i j).2 h

theorem separate : Function.Injective matching := by
  intro r s h
  have e : readRow r.val = readRow s.val :=
    funext fun i => congrArg (fun f : Matching 8 => f i) h
  exact Subtype.ext ((checked r).1.symm.trans
    ((congrArg writeRow e).trans (checked s).1))

theorem xor_lower : 268 ≤ numStableMatchings xorProfile := by
  classical
  let pick := fun i : Fin rows.length => (⟨rows.get i, List.get_mem _ i⟩ : Row)
  have hinj : Function.Injective pick := by
    intro i j h
    have he : rows.get i = rows.get j := congrArg Subtype.val h
    exact (List.nodup_iff_injective_get.mp finiteRows.2.1) he
  calc
    268 = Fintype.card (Fin rows.length) := by rw [Fintype.card_fin,finiteRows.1]
    _ ≤ numStableMatchings xorProfile := Fintype.card_le_of_injective
      (fun i => (⟨matching (pick i), strictStable (pick i)⟩ :
        {μ : Matching 8 // IsStable xorProfile μ}))
      (fun _ _ h => hinj (separate (congrArg Subtype.val h)))

theorem eight_lower :
    IrvingLeather.irvingLeatherCount 3 ≤ IrvingLeather.maxStableMatchings (2^3) := by
  change 268 ≤ IrvingLeather.maxStableMatchings 8
  exact xor_lower.trans (IrvingLeather.SmallCases.profile_lower _)

/-- Exact for this specified strict profile. The upper bound starts
    with any stable assignment and counts its compatible round cuts. -/
theorem xor_exact : numStableMatchings xorProfile = 268 := by
  apply Nat.le_antisymm _ xor_lower
  apply IrvingLeather.XorSplit.count_upper xorProfile
  · intro i w
    change (low i w).val + (7 - (low i w).val) + 1 = 8
    omega
  · exact fun _ _ => rfl

#print axioms xor_exact
#print axioms strictStable
#print axioms separate
#print axioms eight_lower

end IrvingLeather.EightProof
