import Direct.CutLong

/-! Screen coordinates by estimated flip counts and prove the rank learner succeeds. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]

def head (w : I → ℕ) (q : ℕ) := univ.filter (fun i => 2*q ≤ w i)

def estimates (w : I → ℕ) (f : Word I → Bool) (k q : ℕ) :=
  ∀ i, w i ≤ k * mass (switched f i) + q ∧ k * mass (switched f i) ≤ w i + q

variable {w : I → ℕ} {f : Word I → Bool} {k q a : ℕ} {U : Finset I}
  {B : Set (Word I)}

theorem head_in (core : Core f U B) (low : k * mass B < q)
    (ok : estimates w f k q) : head w q ⊆ U := by
  intro i m
  by_contra out
  have p := Nat.mul_le_mul_left k (outside core out)
  have u := (ok i).1
  have v : 2*q ≤ w i := (mem_filter.mp m).2
  omega

theorem not_kept (ok : estimates w f k q) {i : I} (m : i ∉ head w q) :
    k * mass (switched f i) ≤ 3*q := by
  have a := (ok i).2
  have b : ¬ 2*q ≤ w i := fun e => m (mem_filter.mpr ⟨mem_univ _,e⟩)
  omega

theorem omitted (ok : estimates w f k q) (U : Finset I) :
    k * (∑ i ∈ U \ head w q, mass (switched f i)) ≤ U.card * (3*q) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ U \ head w q, (3*q) := sum_le_sum
      fun _ m => not_kept ok (mem_sdiff.mp m).2
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

theorem handle_deep (T r : ℕ) (t : Budget.Tree I) (fr : t.fresh) (b : t.rank ≤ r)
    (small : k * (profile T r * space I) < 2^T*q) :
    k * mass (deep T t) < q := by
  have h := (Nat.mul_le_mul_left k (total_deep T r t fr b)).trans_lt small
  rw [Nat.mul_left_comm k (2^T)] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem prepared (T r : ℕ) (t : Budget.Tree I) (fr : t.fresh) (b : t.rank ≤ r)
    (small : k * (profile T r * space I) < 2^T*q)
    (cover : profile T r * (3*q) + q ≤ a)
    (ok : estimates w t.read k q) :
    (head w q).card < profile T r ∧
    ∃ g, k * err t.read g Set.univ ≤ a ∧ fits (head w q) Set.univ g r := by
  have core := shallow_decides T t
  have low := handle_deep T r t fr b small
  have count := few_names T r t b
  refine ⟨(card_le_card (head_in core low ok)).trans_lt count,?_⟩
  have good := (omitted ok _).trans (Nat.mul_le_mul_right _ count.le)
  have pay : k * ((∑ i ∈ keys (prune T t) \ head w q, mass (switched t.read i)) +
        mass (deep T t)) ≤ a := by
    rw [Nat.mul_add]
    exact (Nat.add_le_add good low.le).trans cover
  obtain ⟨z,h⟩ := good_fix core pay
  exact ⟨_,h,frozen_fits t _ z b⟩

/-- The exact-tree promise and numerical error conditions now suffice.
The algorithm receives only the two tables, lengths and tolerances. -/
theorem screened {W : Scores I} {d : ℕ} (T r : ℕ) (t : Budget.Tree I)
    (fr : t.fresh) (b : t.rank ≤ r) (p : 0 < k)
    (small : k * (profile T r * space I) < 2^T*q)
    (cover : profile T r * (3*q) + q ≤ a)
    (ok : estimates w t.read k q)
    (lab : accurate W t.read k a d (head w q) Set.univ) :
    (head w q).card < profile T r ∧
    ∃ u : Budget.Tree I, search (decideLeaf W a) d (head w q) Set.univ r = some u ∧
      u.fresh ∧ u.only (· ∈ head w q) ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ d ∧
      2^d * err t.read u.read Set.univ ≤
        profile d r * (2^d*(3*a/k) + space I) := by
  obtain ⟨count,g,e,fit⟩ := prepared T r t fr b small cover ok
  refine ⟨count,?_⟩
  simpa only [full_size] using learn_uniform p e lab fit

end Direct.Cut
