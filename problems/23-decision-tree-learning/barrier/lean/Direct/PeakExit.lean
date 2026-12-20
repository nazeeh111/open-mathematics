import Direct.PeakPrice

/-! Finite boundary validity and recovery, including truncated paths and adversarial packet contents. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Exit
variable {V : Type} [DecidableEq V] {i q k w b e : ℕ}

/-- At most |S| initial vertices can stay in S. The path starts
at position i. Only its first |S|+1 terms have to be defined
in the finite tree. -/
theorem first (S : Finset V) (v : ℕ → V) (pos : V → ℕ)
    (path : ∀ j ≤ S.card, pos (v j) = i+j) :
    ∃ t ≤ S.card, v t ∉ S ∧ ∀ j < t, v j ∈ S := by
  have exists_out : ∃ t, t ≤ S.card ∧ v t ∉ S := by
    by_contra! all
    have key : (range (S.card+1)).card ≤ S.card := by
      apply card_le_card_of_injOn v
      · intro j hj
        exact all j (Nat.le_of_lt_succ (mem_range.mp hj))
      intro a ha b hb eq
      have p := congrArg pos eq
      rw [path a (Nat.le_of_lt_succ (mem_range.mp ha)),
          path b (Nat.le_of_lt_succ (mem_range.mp hb))] at p
      omega
    rw [card_range] at key
    omega
  obtain ⟨bound,out⟩ := Nat.find_spec exists_out
  refine ⟨Nat.find exists_out,bound,out,?_⟩
  intro j hj
  exact Classical.byContradiction fun h => Nat.find_min exists_out hj ⟨by omega,h⟩

/-- Even a malicious single-level certificate must satisfy the size
condition. A valid one cannot contain a bottom vertex. -/
theorem single (S : Finset V) (v : ℕ → V) (pos : V → ℕ)
    (path : ∀ j, i+j ≤ q+b+2 → pos (v j) = i+j)
    (atStage : i ≤ q) (wellFormed : S.card*w < k) (round : k ≤ b*w) :
    ∃ t, i+t < q+b+2 ∧ v t ∉ S ∧ ∀ j < t, v j ∈ S := by
  have small : S.card < b := by
    by_contra! h
    have a := Nat.mul_le_mul_right w h
    omega
  obtain ⟨t,h,u,z⟩ := first S v pos (i := i) (fun j d => path j (by omega))
  exact ⟨t,by omega,u,z⟩

/-- The same exit, followed by the checkpoint guarantee if the read
budget runs out before reaching it. Both branches stay inside the path. -/
theorem recover (S : Finset V) (v : ℕ → V) (pos : V → ℕ)
    (path : ∀ j, i+j ≤ q+k+2 → pos (v j) = i+j)
    (atStage : i ≤ q) (size : S.card ≤ k) (h : 0 < i)
    {I : Type} [DecidableEq I] {H n s : ℕ} {Q : ℕ → Finset I}
    (cost : ∀ t, (Q t).card ≤ 2*w) (guardBound : (Delay.guard Q H i).card ≤ n)
    (slack : 6*w*H ≤ k) (period : 0 < H)
    (stopped : s = q+k+2 ∨ n+k < (Delay.trace Q s).card) :
    (∃ t, i+t ≤ s ∧ v t ∉ S ∧ ∀ j < t, v j ∈ S) ∨
    (let t := 1+H*((s-1-H)/H)
     2*H+1 ≤ s ∧ i ≤ t ∧ t+H ≤ s ∧ v (t-i) ∈ S ∧ v (t+H-i) ∈ S) := by
  obtain ⟨d,bound,out,inside⟩ := first S v pos (i := i) (fun j d => path j (by omega))
  by_cases found : i+d ≤ s
  · exact Or.inl ⟨d,found,out,inside⟩
  have over := stopped.resolve_left (by omega)
  obtain ⟨enough,left,middle,_⟩ :=
    Delay.emergency cost guardBound over slack period h (show s < i+d by omega)
  right
  dsimp only
  have div := Nat.div_add_mod (s-1-H) H
  exact ⟨enough,left,by omega,inside _ (by omega),inside _ (by omega)⟩

end Exit

end Direct.Peak
