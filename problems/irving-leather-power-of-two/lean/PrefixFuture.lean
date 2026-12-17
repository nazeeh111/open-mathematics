import PrefixTotal

/-!
# The minimum average size of a future at saturation

For each label x count the first formations of noninitial partnerships
whose support contains x. On a history without returns this counts the
changes of men in the inclusive future of the first event on label x.
The bounds below concern any sequence of permutations visiting every
pair. They refer only to first meetings, even if a partner can return.
-/

namespace IrvingLeather.Prefix
open Finset IrvingLeather.Meeting
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {n : ℕ}
variable (π : ℕ → Equiv.Perm (Fin n)) (T : ℕ)
variable (init : π 0 = Equiv.refl (Fin n))
variable (sat : ∀ a b, ∃ t ≤ T, π t a = b)

def spread (x : Label n) : ℕ :=
  ∑ a : Label n, ∑ b : Label n, if a ≠ b ∧ x ∈ scope π T a b then 1 else 0

include sat in
lemma arrives_all (a b : Label n) : arrival π T a b ≤ T := by
  obtain ⟨t,ht,e⟩ := sat a b
  refine le_trans ?_ ht
  unfold arrival
  apply Nat.find_min'
  exact Or.inl e

lemma all_early (t : Label n → ℕ) (h : ∀ a, t a ≤ T) :
    early t T (n+1) = univ := by
  ext i
  have u : rank t i ≤ n := by
    unfold rank
    exact (card_le_univ _).trans (by simp [Label])
  simp [early,met,h,Nat.lt_succ_of_le u]

include init in
lemma spread_total :
    (∑ x, spread π T x) + n = ∑ a, ∑ b, #(scope π T a b) := by
  let F := fun (x a b : Label n) =>
    (if a ≠ b ∧ x ∈ scope π T a b then 1 else 0 : ℕ)
  have point (a b : Label n) : (∑ x, F x a b) + (if a=b then 1 else 0)
      = #(scope π T a b) := by
    by_cases e : a = b
    · subst b
      simp [F,scope,own π T init,past]
    · simp [F,e]
  have sw : (∑ x, spread π T x) = ∑ a, ∑ b, ∑ x, F x a b := by
    unfold spread
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
  have diag : (∑ a : Label n, ∑ b : Label n, (if a = b then 1 else 0 : ℕ)) = n := by
    simp [Label]
  have a := sum_congr (s₁ := univ) rfl (fun a _ =>
    sum_congr (s₁ := univ) rfl fun b _ => point a b)
  simp only [sum_add_distrib,diag] at a
  rw [sw]
  exact a

include init sat in
theorem saturation :
    2 * (n * (n ^ 2)) ≤ 3 * (∑ x, spread π T x) + 2 * n := by
  have p := prefix_total π T init (fun _ => n+1) (fun _ => n+1)
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _)
    (fun _ _ _ => ⟨Nat.le_succ _, Nat.le_succ _⟩)
  have h (a : Label n) : W π T a (n+1) = univ :=
    all_early T _ (arrives_all π T sat a)
  have k (b : Label n) : M π T b (n+1) = univ :=
    all_early T _ (fun a => arrives_all π T sat a b)
  simp only [h,k,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,Nat.cast_id] at p
  rw [sum_comm (f := fun b a => #(scope π T a b)), ← spread_total π T init] at p
  omega

include init sat in
theorem large_future (hn : 0 < n) :
    ∃ x, 2 * n ^ 2 ≤ 3 * spread π T x + 2 := by
  by_contra! q
  have h : (∑ x, (3 * spread π T x + 2)) < ∑ _x : Label n, 2 * n ^ 2 := by
    apply sum_lt_sum_of_nonempty ⟨⟨0,hn⟩,mem_univ _⟩
    exact fun x _ => q x
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id] at h
  have b := saturation π T init sat
  rw [Nat.mul_comm n 2] at h
  exact Nat.not_lt.mpr b h

#print axioms saturation
#print axioms large_future
end
end IrvingLeather.Prefix
