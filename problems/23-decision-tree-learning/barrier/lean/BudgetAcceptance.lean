import Direct.BudgetProjection
import Direct.BudgetEnvelope
import Direct.BudgetTrace
import Direct.BudgetLedger
import Direct.BudgetProduct
import Direct.BudgetClock
import Direct.BudgetDemand
import Direct.BudgetComplete

/-! Independent statements consuming the prices and the projection. -/

open Finset Direct.Budget
open scoped Classical
noncomputable section
namespace CheckBudget

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {F : Family I J} {law : (I → Bool) → Bool → Prop}
    {r : Direct.Budget.Tree (I × J)} {b : ℕ}

theorem partial_rank (fr : r.fresh) (a : ∀ i, Represented (F i))
    (h : ∀ z, law (labels F z) (r.read z)) :
    ∃ t : Direct.Budget.Tree I, t.fresh ∧ t.only (live F) ∧
      t.weight (fun i => best (F i)-1) ≤ r.rank ∧
      ∀ z, law (labels F z) (t.read (labels F z)) :=
  projection r fr a h

theorem paths (fr : r.fresh) (a : ∀ i, Represented (F i))
    (h : Separates F law r) {w : I → ℕ}
    (floor : ∀ i, w i ≤ best (F i)-1) (size : r.volume ≤ 2^b) :
    ∃ t : Direct.Budget.Tree I, t.fresh ∧ t.depth w ≤ b-1 ∧
       ∀ z, law (labels F z) (t.read (labels F z)) :=
  affordable fr a h floor size

theorem combined (w : I → ℕ) (S : Finset I) (T : Finset J)
    (t : Direct.Budget.Tree (Pos I J)) (yes : ∀ x, t.read x = true ↔ goals S T x) :
    (∑ i ∈ S, w i) + T.card ≤ t.weight (pays w) :=
  pair_weight w S T t yes

theorem no_missing {D S : Finset I} {f l u g v : Bitfun I} {y : I → Bool}
    (a : IsBlock f D g) (lo : ∀ z, l z ≤ f z) (hi : ∀ z, f z ≤ u z)
    (low : restrictTo l D y = v) (high : restrictTo u D y = v)
    (e : active v) (c : reads S v) :
    D ⊆ S ∧ g = v :=
  retains a lo hi low high e c

omit [DecidableEq I] in
theorem supports {S : Finset I} {T : Finset J}
    {w : I → ℕ} {p : J → ℕ} {e : I → J}
    (one : Function.Injective e) (into : ∀ i ∈ S, e i ∈ T)
    (cap : ∀ i ∈ S, p (e i) ≤ 7*w i) :
    (sets S w b).card ≤ (sets T p (7*b)).card :=
  send_sets one into cap

theorem free_count {S T : Finset I} {w : I → ℕ}
    (dis : Disjoint S T) (zero : ∀ j ∈ T, w j = 0) :
    (sets S w b).card * 2^T.card ≤ (sets (S ∪ T) w b).card :=
  add_free dis zero

theorem product (T : Finset I) (w : I → ℕ) (z : ℕ) (pos : 1 ≤ z) :
    (sets T w b).card * z^(∑ i ∈ T, w i) ≤
       z^b * ∏ i ∈ T, (1 + z ^ w i) :=
  count_power T w b z pos

theorem accounting {t p W K : ℕ} (fee : K+3*p ≤ 7*W) (pos : p = 0 → W = 0)
    (small total child : ℕ) :
    1 + K + t ≤ 7*(lower small total child W t-1) :=
  aggregation fee pos small total child

theorem clock {d l A H : ℕ} (one : 1 ≤ H) (take : 2^l * H ≤ A) (count : ℕ)
    (small : count ≤ 2^(d+l)) :
    (d+1)*H*2^b*3^l*count ≤ (d+1)*2^(b+d)*A^2*A :=
  finite_bound one take count small

end CheckBudget

#print axioms CheckBudget.partial_rank
#print axioms CheckBudget.paths
#print axioms CheckBudget.combined
#print axioms CheckBudget.no_missing
#print axioms CheckBudget.accounting
