import SixConnect
import Coverage

namespace Legendre

set_option maxRecDepth 3000 in
theorem cyclicCheck : remaining.all (fun u => (classOf u).all fun v =>
    decide (u ≠ 1 → v=1 ∨ v=u ∨ v=u^2)) = true := by decide

theorem common_remaining {a b : ZMod 333 → ℤ} (h : IsPair a b)
    {u : ZMod 333} (hu : IsUnit u) (f : Common a b u) : u ∈ remaining := by
  letI : Nontrivial (ZMod 37) := ⟨0, 1, by decide⟩
  rcases cover u (commonModThree h hu f) (hu.map cut37).ne_zero with e|e
  · exact e
  obtain ⟨n,_,hf⟩ := List.any_eq_true.mp e
  have p := f.pow n
  have unit := hu.pow n
  exfalso
  rcases of_decide_eq_true hf with e | e | e | e
  · rw [e] at p
    exact no112 h p.1
  · exact no37four h unit p e
  · exact no37nine h unit p e
  · exact Six.noCommonSix h unit p e

theorem exact_common {a b : ZMod 333 → ℤ} (h : IsPair a b) :
    ∃ H ∈ groups, ∀ u, (IsUnit u ∧ Common a b u) ↔ u ∈ H := by
  have identity : IsUnit (1:ZMod 333) ∧ Common a b 1 :=
    ⟨isUnit_one,fun i => by simp,fun i => by simp⟩
  by_cases live : ∃ u : ZMod 333, (IsUnit u ∧ Common a b u) ∧ u ≠ 1
  · obtain ⟨u,⟨hu,f⟩,ne⟩ := live
    have small := common_remaining h hu f
    refine ⟨classOf u,among u,fun v => ⟨?_,?_⟩⟩
    · intro h'
      have m := common_remaining h h'.1 h'.2
      have p := common_remaining h (hu.mul h'.1) (f.mul h'.2)
      have q := common_remaining h ((hu.pow 2).mul h'.1) ((f.pow 2).mul h'.2)
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp checkClosed _ small) _ m) ne p q
    · intro hv
      have k := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp cyclicCheck _ small) _ hv)
      rcases k ne with rfl|rfl|rfl
      · exact identity
      · exact ⟨hu,f⟩
      · exact ⟨hu.pow 2,f.pow 2⟩
  · refine ⟨[1],by decide,fun u => ?_⟩
    rw [List.mem_singleton]
    exact ⟨fun t => Classical.byContradiction fun ne => live ⟨u,t,ne⟩,fun eq => eq.symm ▸ identity⟩

/-- The complete common-multiplier exclusion, allowing an independent
translation on each row and including the trivial group. -/
theorem common_multiplier_groups {a b : ZMod 333 → ℤ} (h : IsPair a b) :
    ∃ H ∈ ([[1], [1,73], [1,10,100], [1,121,322], [1,211,232]] :
        List (List (ZMod 333))),
    ∀ u, (IsUnit u ∧ Multiplier a u ∧ Multiplier b u) ↔ u ∈ H := by
  obtain ⟨H,hH,hc⟩ := exact_common (shifted_pair h)
  refine ⟨H,hH,fun u => ?_⟩
  rw [← hc u]
  by_cases hu : IsUnit u
  · rw [center_equiv hu h.2.1, center_equiv hu h.2.2.1]
    rfl
  · simp [hu]

end Legendre
