import Direct.CrownMoves
import Direct.CrownBlock
import Direct.CrownOrder
import Direct.CrownEnd
import Direct.CrownDisjoint

/-! Consumers of the hidden hierarchy arguments, without access to any
particular unknown comparator, tree ordering, or cost oracle. -/

open Finset UniformBarrier Direct Direct.Crown
open scoped Classical
noncomputable section
namespace CheckCrown

variable {I : Type} [DecidableEq I] [Fintype I]

theorem extension (f : Fb I) (S : Finset I) (x y u : Input I)
    (up : increasing f) (xok : live (slice f S x)) (yok : live (slice f S y))
    (bad : slice f S x u ≠ slice f S y u) (off : ∀ i ∈ S, x i = y i) :
    ∃ j, j ∉ S ∧ ∀ T, S ⊆ T → moduleOn f T → j ∈ T :=
  enlarge up yok _ le_rfl xok bad off

theorem terms (f : Compare.Labels I) (up : Monotone f)
    (K : Compare.ListOf I) (b : Bool) (A X R : Finset I)
    (sub : X ⊆ A) (t : cellTerm f b A X R) (new : R ∉ sent f K b A X) :
    ∃ C, Compare.minimal f b C ∧ C ∉ K ∧ C \ A = R :=
  lift_fresh up sub t K new

theorem counting (f : Compare.Labels I) (up : Monotone f)
    (L R : Compare.ListOf I) (A : Finset I) (pass : separates f L R A) :
    (∑ X ∈ A.powerset, (pivotalPairs (sent f L true A X) (sent f R false A X)).card)
      ≤ (pivotalPairs L R).card :=
  separated_pivots up pass

theorem forced (f : Compare.Labels I) (L R : Compare.ListOf I) (A B P N : Finset I)
    (pass : separates f L R A) (sub : B ⊆ A) (pair : (P,N) ∈ pivotalPairs L R)
    (fail : ¬coversPair f P N B) : P ∩ N ⊆ A :=
  force_common pass sub pair fail

theorem cherryMin (f : Fb I) (t : UniformBarrier.Tree I) (eq : t.run = f) :
    2 * V f ≤ t.leaves := comparator t eq

theorem subcubes (f : Fb I) (b : Bool) (a : attainable f b) :
    U b f = 1 ↔ box f b := U_iff_box a

theorem lower (S : Finset I) (J f : Fb I) (Q : Bool → Fb I) (h : Split S J Q f) :
    V J * (V (Q false) + V (Q true)) ≤ V f := dominant_product h

theorem cuts (S : Finset I) (J f : Fb I) (Q : Bool → Fb I) (h : Split S J Q f)
    (b : Bool) (noncube : 2 ≤ U b J) (side : live (Q b)) :
    U b (Q b) ≤ V f ∧ 2 * V (Q b) ≤ U b f :=
  ⟨dominant_transfer h noncube side, dominant_double h noncube side⟩

theorem reserve (S : Finset I) (J f : Fb I) (x : Input I) (b : Bool)
    (h : Span S J f b x) (p : live J) : 2 * bank J ≤ bank f :=
  h.gain p

theorem planning (S : Finset I) (J f : Fb I) (Q : Bool → Fb I) (h : Split S J Q f)
    (act : live J) (big : 2 ≤ V f) (m n : ℕ) (a : good (Q false) m) (b : good (Q true) n) :
    paid f (chooseCost m n) ∧ paid f (max (m + charge J false) (n + charge J true)) :=
  ⟨h.prediction act big a b,h.nonliteral act big a b⟩

theorem heavy (S : Finset I) (J f : Fb I) (Q : Bool → Fb I) (h : Split S J Q f)
    (p : 2 ≤ V J) (q : 2 ≤ V (Q false) + V (Q true)) (b : Bool)
    (m n : ℕ) (a : paid J n) (r : good (Q b) m) : paid f (n+m) :=
  h.heavy p q a r

theorem flip (S : Finset I) (J f : Fb I) (Q : Bool → Fb I) (h : Split S J Q f)
    (b : Bool) (side : live (Q b)) (few : V (Q false) + V (Q true) < 2) :
    V (Q b) = 1 ∧ Split (univ \ S) (Q b) (opposite J b) f :=
  h.light_factor side few

theorem ordinary (f : Fb I) (l : List (Fb I × ℕ)) (t : ℕ) (a : 2 ≤ V f)
    (p : 2^t * productV l ≤ 2 * V f) (fit : productV l ≤ V f) (ok : feasible l)
    (copy : ∀ v, l = [v] → V f < 2 * V v.1 → ∃ S b z, Span S v.1 f b z) :
    paid f (spent l+t) := route_cost l a p fit ok copy

theorem extra (f : Fb I) (l : List (Fb I × ℕ)) (t : ℕ) (a : 2 ≤ V f)
    (p : 2^t * productV l ≤ 2 * V f) (fit : productV l ≤ V f) (ok : feasible l)
    (small : ∀ v, l = [v] → 2 * V v.1 ≤ V f) :
    paid f (spent l+t+1) := spare l a p fit ok small

theorem accuracy (t u : Fan.DT I) (k m r : ℕ) (e : ℚ)
    (fresh : Fan.fresh t) (agree : t.run = u.run)
    (size : u.leaves ≤ 2^k) (pos : 1 ≤ k) (cost : good t.run r)
    (est : Predict (3*(9*k+m)) r t) (small : (1/2:ℚ)^m ≤ e) :
    let d := 3*(9*k+m)
    (Fan.trim d t).leaves ≤ 2^d ∧
      Fan.loss (Fan.trim d t) u ≤ (Fintype.card (Input I) : ℚ) * e :=
  output_bound fresh agree size pos cost est small

#print axioms counting
#print axioms extension
#print axioms lower
#print axioms cuts
#print axioms ordinary
#print axioms accuracy

end CheckCrown
