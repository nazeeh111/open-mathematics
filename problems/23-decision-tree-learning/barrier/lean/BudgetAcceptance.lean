import Direct.BudgetProjection
import Direct.BudgetEnvelope
import Direct.BudgetTrace
import Direct.BudgetLedger
import Direct.BudgetProduct
import Direct.BudgetClock
import Direct.BudgetDemand
import Direct.BudgetComplete
import Direct.BudgetClasses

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

theorem group_trace {F : Set J → Prop} {D : Set (Set I)} {u v : I}
    {e : I → J} (inj : Function.Injective e) (outside : Set J)
    (rows : ∀ r ∈ D, MinRow (F ∘ pinRows e outside) r)
    (test : Screen (F ∘ pinRows e outside) D)
    (h : SymmetricRows F (e u) (e v)) :
    SymmetricRows (· ∈ D) u v :=
  pivot_row inj outside rows test h

variable {U V : Type} {seen : I → U} {real : J → V} {pick : U → I}

theorem inject {G : Bool → Set J → Prop} {K : Bool → Set (Set I)}
    {z : Bool → Set J} {e : I → J} (inj : Function.Injective e)
    (rows : ∀ d, ∀ r ∈ K d, MinRow (G d ∘ pinRows e (z d)) r)
    (check : Filled K)
    (opposite : ∀ d s, G d (pinRows e (z d) s) → ∀ t ∈ K (!d), ¬ Disjoint t s)
    (same : ∀ i j, real i = real j → ∀ d, SymmetricRows (G d) i j)
    (test : ∀ i j, (∀ d, SymmetricRows (· ∈ K d) i j) → seen i = seen j)
    (here : ∀ u, seen (pick u) = u) :
    Function.Injective (fun u => real (e (pick u))) :=
  class_injection inj rows check opposite same test here

omit [DecidableEq I] [DecidableEq J] in
theorem subset_count {e : I → J} (A : Finset U) (B : Finset V)
    (w : U → ℕ) (p : V → ℕ) (price : J → ℕ) (charge : I → ℕ)
    (inj : Function.Injective (fun u => real (e (pick u))))
    (range_ok : ∀ u ∈ A, real (e (pick u)) ∈ B)
    (least : ∀ j, p (real j) ≤ price j)
    (under : ∀ i, price (e i) ≤ 7 * charge i)
    (proxy : ∀ u, w u = charge (pick u)) :
    (sets A w b).card ≤ (sets B p (7*b)).card :=
  budget_classes A B b w p price charge inj range_ok least under proxy

end CheckBudget

#print axioms CheckBudget.partial_rank
#print axioms CheckBudget.paths
#print axioms CheckBudget.combined
#print axioms CheckBudget.no_missing
#print axioms CheckBudget.accounting
#print axioms CheckBudget.inject
#print axioms CheckBudget.subset_count
