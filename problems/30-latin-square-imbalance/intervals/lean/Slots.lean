import Incidence

/-!
# Lifting a changing partition of the rows

A slot may receive different rows at each symbol class.
The order of the ranks in a slot is irrelevant to the matching argument.
-/
namespace Balance.Groups
open Finset

variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Slots (n : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [DecidableEq κ] where
  c : Fin n → ι
  atSlot : Fin n → ι → κ
  width : κ → ℕ
  decode : Fin n ≃ (Σ k, Fin (width k))
  row : ∀ i k, ∑ j, (if atSlot i j=k then size c j else 0) = width k
  col : ∀ k j, size (fun i => atSlot i j) k = width k
  wide : ∀ k, 101 ≤ width k
  big : ∀ j, 100 ≤ size c j
  parity : ∀ k, width k%2=0 → ∀ j, size c j%2=0

namespace Slots

variable (S : Slots n ι κ)
def count (k : κ) (i : Fin n) (j : ι) :=
  if S.atSlot i j=k then size S.c j else 0

omit [Fintype κ] in
theorem req (k : κ) : Nonempty (Requests S.c (S.count k) (S.width k)) := by
  refine slot_requests S.c _ (fun i => S.row i k) ?_ ?_ (S.wide k) ?_
  · intro j
    unfold count
    rw [← S.col k j]
    rw [← for_perm (fun i => S.atSlot i j) (Equiv.refl _) k, sum_mul]
    simp [ite_mul]
  · intro i j
    unfold count
    split
    · exact Or.inr (S.big _)
    · exact Or.inl rfl
  · intro h i j
    unfold count
    split
    · exact S.parity k h j
    · rfl

def localOffset (v : Fin n) : ℤ := offset (S.decode v).2

/-- Rank-level realization with the indicated class means. -/
theorem realize_slots : ∃ Q : Layout n,
    (∀ i s, (S.decode (Q.pos i s)).1 = S.atSlot i (S.c s)) ∧
    ∀ i j, ∑ s ∈ univ.filter (fun u => S.c u=j), S.localOffset (Q.pos i s) = 0 := by
  classical
  let R (k : κ) := Classical.choice (S.req k)
  let h (i v : Fin n) := (R (S.decode v).1).cls i (S.decode v).2
  have hr (i j) : size (h i) j = size S.c j := by
    rw [← for_perm (h i) (Equiv.refl _) j]
    change (∑ v, if (R (S.decode v).1).cls i (S.decode v).2 = j
               then (1:ℕ) else 0) = _
    rw [Equiv.sum_comp S.decode (fun z =>
      if (R z.1).cls i z.2 = j then (1:ℕ) else 0),Fintype.sum_sigma]
    have cnt (k : κ) :
        (∑ u, if (R k).cls i u=j then (1:ℕ) else 0) = S.count k i j :=
      (for_perm _ (Equiv.refl _) _).trans ((R k).perRow i j)
    simp_rw [cnt]
    simp [count]
  have hc (v j) : size (fun i => h i v) j = size S.c j :=
    (R (S.decode v).1).perRank (S.decode v).2 j
  obtain ⟨Q,hQ⟩ := place S.c h hr hc
  refine ⟨Q,?_,?_⟩
  · intro i s
    let z := S.decode (Q.pos i s)
    have hpos : 0 < size ((R z.1).cls i) (S.c s) :=
      card_pos.mpr ⟨z.2,mem_filter.mpr ⟨mem_univ _,hQ i s⟩⟩
    rw [(R z.1).perRow] at hpos
    by_contra hn
    have hn' : S.atSlot i (S.c s) ≠ z.1 := Ne.symm hn
    exact (Nat.ne_of_gt hpos) (if_neg hn')
  · intro i j
    have hz : (∑ v, if h i v=j then S.localOffset v else 0) = 0 := by
      unfold h localOffset
      rw [Equiv.sum_comp S.decode (fun z =>
        if (R z.1).cls i z.2 = j then offset z.2 else 0),Fintype.sum_sigma]
      exact sum_eq_zero fun k _ => (R k).center i j
    rw [← Equiv.sum_comp (Q.pos i) (fun v =>
      if h i v = j then S.localOffset v else 0)] at hz
    simpa only [sum_filter,hQ] using hz

end Slots
end Balance.Groups
