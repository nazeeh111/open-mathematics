import Equality

/-!
# Invariance under switches of the two outside column pairs

Only the first and last cuts can change. In a Latin position table
each of them separates exactly two symbols at a fixed pair of rows.
-/

namespace Balance
open Finset
variable {n : ℕ}

def trim (a : Fin n) : ℤ := max 1 (min ((n:ℤ)-2) (a.val:ℤ))

private def endpoints (n j : ℕ) : ℤ :=
  (if j = 0 then 1 else 0) + (if j = n-1 then 1 else 0)

private lemma trim_id {i j : Fin n} (h : 4 ≤ n) (hne : i ≠ j) :
    |(i.val:ℤ)-j.val| = |trim i - trim j| + endpoints n i.val + endpoints n j.val := by
  have hij : i.val ≠ j.val := fun e => hne (Fin.ext e)
  have hi := i.isLt
  have hj := j.isLt
  unfold trim endpoints
  rw [abs_eq_max_neg, abs_eq_max_neg]
  split_ifs <;> omega

namespace Layout
variable (P : Layout n)

private lemma endpoint_total (h : 4 ≤ n) (r : Fin n) :
    ∑ s, endpoints n (P.pos r s).val = 2 := by
  rw [Fintype.sum_bijective _ (P.pos r).bijective _ (fun t => endpoints n t.val) (fun _ => rfl)]
  rw [Fin.sum_univ_eq_sum_range (endpoints n)]
  simp only [endpoints, sum_add_distrib, sum_ite_eq', mem_range]
  rw [if_pos (by omega), if_pos (by omega)]
  norm_num

theorem distance_trimmed (h : 4 ≤ n) {r t : Fin n} (hne : r ≠ t) :
    P.D r t = (∑ s, |trim (P.pos r s) - trim (P.pos t s)|) + 4 := by
  have distinct (s : Fin n) : P.pos r s ≠ P.pos t s :=
    fun he => hne ((P.col s).1 he)
  unfold D
  simp_rw [fun s => trim_id h (distinct s)]
  rw [sum_add_distrib, sum_add_distrib, endpoint_total P h, endpoint_total P h]
  ring

theorem extreme_switches (Q : Layout n) (h : 4 ≤ n)
    (he : ∀ i s, trim (P.pos i s) = trim (Q.pos i s)) :
    P.D = Q.D := by
  funext r t
  by_cases ht : r = t
  · subst t; simp
  rw [distance_trimmed P h ht, distance_trimmed Q h ht]
  simp_rw [he]

theorem imbalance_switches (Q : Layout n) (h : 4 ≤ n)
    (he : ∀ i s, trim (P.pos i s) = trim (Q.pos i s)) :
    P.imbalance = Q.imbalance := by
  simp only [imbalance, triple, centered, extreme_switches P Q h he]

end Layout
end Balance
