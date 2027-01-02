import Direct.SectionDepth
import Direct.SectionDepthCert
import Direct.SectionDepthColor

/-!
# A quadratic bound when the high-rank settings differ

Each color class can be made expensive all at once. The projections may
give different decision trees for different colors, but each tree must
read every sensitive bit of its input. Summing those bounds controls the
sensitivity of the logical rule. For an increasing rule this suffices
for a quadratic depth bound.
-/

open Finset UniformBarrier
namespace Direct.Section.Depth
open Repetition.Cut

variable {I C X : Type} [DecidableEq I] {F : Input I → Bool} {k s Δ : ℕ}

/-- Only the sensitive bits are counted across the different trees. -/
theorem sensitivity_by_color [Fintype C] [DecidableEq C] (col : I → C)
    (hk : 2 ≤ k)
    (trees : ∀ c, ∃ t : DT I, t.run = F ∧
      pathCost (fun i => if col i = c then k-1 else 0) t ≤ Nat.log 2 s - 1) :
    Sensitivity F (Fintype.card C * (Nat.log 2 s / (k-1))) := by
  intro x S flip
  have per (c : C) :
      (S.filter fun i => col i = c).card ≤ Nat.log 2 s / (k-1) := by
    obtain ⟨t,eq,cost⟩ := trees c
    have hits := sensitive_cost (fun i => if col i = c then k-1 else 0) t x S
      (by rwa [eq])
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id] at hits
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
      (hits.trans (cost.trans (Nat.sub_le ..)))
  calc
    _ = ∑ c : C, (S.filter fun i => col i = c).card := by
      simpa using (sum_card_fiberwise_eq_card_filter S univ col).symm
    _ ≤ ∑ _c : C, Nat.log 2 s / (k-1) := sum_le_sum fun c _ => per c
    _ = _ := by simp

omit [DecidableEq I] in
theorem rank_one {f : Input I → Bool} (both : ∀ b, f (fun _ => b) = b) :
    RankAtLeast f 1 := by
  intro t eq
  cases t with
  | leaf b =>
    have miss := both (!b)
    rw [← eq, Tree.run] at miss
    cases b <;> contradiction
  | ask i l r =>
    rw [strahler_ask]
    split <;> omega

/-- For an arbitrary logical rule, individual settings already control
the number of sensitive coordinates at every point. -/
theorem individual_sensitivity [Fintype I] [Fintype X] {B : I → Finset X}
    {G : I → Input X → Bool} (support : Supported B G)
    (degree : ∀ i, (neighbors B i).card ≤ Δ)
    (force : ∀ i b x, (∀ p, exclusive B i p → x p = b) → G i x = b)
    (hk : 2 ≤ k) (ranks : ∀ i, ∃ a, RankAtLeast (residual B G a i) k)
    (raw : DT X) (size : raw.leaves ≤ s) (computes : ∀ x, raw.run x = F fun i => G i x) :
    Sensitivity F ((Δ+1) * (Nat.log 2 s / (k-1))) := by
  obtain ⟨col, apart⟩ := color_sets degree
  choose a high using ranks
  obtain ⟨base, same⟩ := common_per_color support apart a
  have bound : Sensitivity F (Fintype.card (Fin (Δ+1)) * (Nat.log 2 s / (k-1))) := by
    apply sensitivity_by_color col hk
    intro c
    let w := fun i => if col i = c then k-1 else 0
    have pay (i : I) : RankAtLeast (residual B G (base c) i) (w i + 1) := by
      by_cases e : col i = c
      · subst c
        rw [same]
        simpa [w,Nat.sub_add_cancel (by omega : 1 ≤ k)] using high i
      have both (b : Bool) : residual B G (base c) i (fun _ => b) = b := by
        apply force i b
        intro p hp
        simp [hp]
      simpa [w,e] using rank_one both
    obtain ⟨t,_,correct,short⟩ := baseline_weighted support (base c) pay raw size computes
    exact ⟨t,correct,short⟩
  rw [Fintype.card_fin] at bound
  exact bound

/-- Each slot may use its own high-rank setting of the shared inputs.
Private forcing keeps every slot nonconstant under all other settings.
Only the logical rule needs to be increasing. -/
theorem individual [Fintype I] [Fintype X] {B : I → Finset X}
    {G : I → Input X → Bool} (inc : Monotone F) (support : Supported B G)
    (degree : ∀ i, (neighbors B i).card ≤ Δ)
    (force : ∀ i b x, (∀ p, exclusive B i p → x p = b) → G i x = b)
    (hk : 2 ≤ k) (ranks : ∀ i, ∃ a, RankAtLeast (residual B G a i) k)
    (raw : DT X) (size : raw.leaves ≤ s) (computes : ∀ x, raw.run x = F fun i => G i x) :
    let m := (Δ+1) * (Nat.log 2 s / (k-1))
    ∃ t : DT I, Fresh t blank ∧ t.run = F ∧ depth t ≤ m*m := by
  exact depth_of_sensitivity inc
    (individual_sensitivity support degree force hk ranks raw size computes)

end Direct.Section.Depth
