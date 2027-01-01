import MarkedVacant
import ThreeSquares
import KernelRaw

/-! A physical post-check. The inputs to the decoder may be untrusted,
and no assumption about the correctness of a proposed completion routine
is needed for soundness. A candidate box can be a single tile or a grid. -/
namespace PalletLoading.Marked
open Lines Grids

/-- Check grid divisibility, containment, pairwise separation and the
requested area. None of these tests lists the tiles inside a grid. -/
def checkOutput (W H a b n : ℕ) (out : List Box) : Bool :=
  @decide (0 < a ∧ 0 < b ∧
     (∀ p ∈ out, Aligned a b p) ∧ (∀ p ∈ out, Within W H p) ∧
     out.Pairwise Apart ∧ n*(a*b) ≤ (out.map Samples.Weight).sum)
    (by unfold Aligned Within Apart
        infer_instance)

theorem output_sound {W H a b n : ℕ} {out : List Box}
    (ok : checkOutput W H a b n out = true) : RealPacks W H a b n := by
  unfold checkOutput at ok
  simp only [decide_eq_true_eq] at ok
  obtain ⟨pa,pb,grid,inside,apart,area⟩ := ok
  have cert := Samples.list_cert out grid inside apart
  exact (cert.weaken le_rfl area).sound pa pb

/-- The caller may propose any completion of the decoded marked rows,
including the result of an unverified algorithm. The final physical test
alone supplies the packing, even when intermediate data are inaccurate. -/
def finish (W H a b n : ℕ) (requests : List Request) (U V : List Record)
    (propose : List Profile → Option (List Box)) : Bool :=
  match readRows a b requests U V with
  | none => false
  | some rows =>
    match propose rows with
    | none => false
    | some out => checkOutput W H a b n out

theorem finish_sound {W H a b n : ℕ} {requests : List Request} {U V : List Record}
    {propose : List Profile → Option (List Box)}
    (ok : finish W H a b n requests U V propose = true) :
    RealPacks W H a b n := by
  unfold finish at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  exact output_sound ok

/-- Connect the same post-check to the established Lean waste kernel.
This kernel has its own numerical thresholds. -/
def original (A B u v n : ℕ) (requests : List Request) (U V : List Record)
    (propose : List Profile → Option (List Box)) : Bool :=
  match Waste.kernel A B u v n with
  | .yes => true
  | .no => false
  | .search p => finish p.W p.H p.a p.b p.n requests U V propose

theorem original_sound {A B u v n : ℕ} (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    {requests : List Request} {U V : List Record}
    {propose : List Profile → Option (List Box)}
    (ok : original A B u v n requests U V propose = true) :
    RealPacks A B u v n := by
  apply (Waste.correct (A:=A) (B:=B) hu hv hn).2.mpr
  unfold original at ok
  cases eq : Waste.kernel A B u v n with
  | yes => trivial
  | no => simp [eq] at ok
  | search p =>
    rw [eq] at ok
    exact finish_sound ok

end PalletLoading.Marked
