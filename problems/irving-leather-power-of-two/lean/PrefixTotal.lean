import PrefixReach

/-!
# The personal cutoff inequality for histories of permutations

On each side select the first h (respectively k) distinct partners,
including time zero. Three times their total inclusive support, summed
over both sides, is at least twice the sum of the squares of the selected
list lengths plus twice the number of initial pairs. Removing the initial
partnerships gives the version for changes only.
-/

namespace IrvingLeather.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {n : ℕ}
variable (π : ℕ → Equiv.Perm (Fin n)) (T : ℕ)
variable (init : π 0 = Equiv.refl (Fin n))
variable (h k : Label n → ℕ)
variable (pos : ∀ a, 0 < h a) (pos' : ∀ b, 0 < k b)
variable (adj : ∀ a b, arrival π T a b ≤ T → h a ≤ k b + 1 ∧ k b ≤ h a + 1)

include init pos pos' adj in
theorem prefix_total :
    2 * ((∑ a, #(W π T a (h a)) ^ 2) + (∑ b, #(M π T b (k b)) ^ 2) + n) ≤
    3 * ((∑ a, ∑ b ∈ W π T a (h a), #(scope π T a b)) +
      (∑ b, ∑ a ∈ M π T b (k b), #(scope π T a b))) := by
  have p (a b : Label n) :
      2 * (weight (W π T a (h a)) (rank (arrival π T a)) b +
        weight (M π T b (k b)) (rank fun x => arrival π T x b) a +
        (if a = b then 1 else 0)) ≤
      weight (W π T a (h a)) (fun y => #(scope π T a y)) b +
        weight (M π T b (k b)) (fun x => #(scope π T x b)) a +
      2 * (deposit (arrival π T a) (scope π T a) T (h a) b +
        deposit (fun x => arrival π T x b) (fun x => scope π T x b) T (k b) a) := by
    by_cases hm : arrival π T a b ≤ T
    · exact pairwise π T init a b (h a) (k b) (pos a) (pos' b)
        (adj a b hm).1 (adj a b hm).2
    · have e : a ≠ b := fun h => hm (by rw [← h,own π T init]; exact Nat.zero_le _)
      simp [weight,W,M,early,met,e,hm,deposit]
  have tot := sum_le_sum (s := univ) (fun a _ =>
    sum_le_sum (s := univ) fun b _ => p a b)
  have co₁ := sum_le_sum (s := univ) fun a _ => man_cover π T init a (h a)
  have co₂ := sum_le_sum (s := univ) fun b _ => woman_cover π T b (k b)
  have r₁ := sum_congr (s₁ := univ) rfl fun a _ =>
    rank_sum (arrival π T a) T (h a) (man_inj π T a)
  have r₂ := sum_congr (s₁ := univ) rfl fun b _ =>
    rank_sum (fun a => arrival π T a b) T (k b) (woman_inj π T b)
  simp only [sum_add_distrib, ← Finset.mul_sum] at co₁ co₂ r₁ r₂ tot
  rw [sum_comm (f := fun a b => weight (M π T b (k b))
      (rank fun x => arrival π T x b) a),
    sum_comm (f := fun a b => weight (M π T b (k b))
      (fun x => #(scope π T x b)) a),
    sum_comm (f := fun a b => deposit (fun x => arrival π T x b)
      (fun x => scope π T x b) T (k b) a)] at tot
  have diag : (∑ a : Label n, ∑ b : Label n, (if a = b then 1 else 0 : ℕ)) = n := by
    simp [Label]
  simp only [diag, W, M, weight_sum] at tot
  simp only [W,M,sq] at co₁ co₂ ⊢
  omega

#print axioms prefix_total
#print axioms early_card
end
end IrvingLeather.Prefix
