import Direct.EdgeGateTotal
import Direct.EdgeGateSpend
import Direct.EdgeGateOutput
import Direct.EdgeGateSize
import Direct.EdgeGateFork
import Direct.EdgeGateMatching

/-! Independent use of the graph-gate results. -/

open Finset Direct.Band UniformBarrier Direct.Crown Direct.GraphGate
open scoped Classical
noncomputable section
namespace CheckGraphGate
set_option exponentiation.threshold 1024

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {E : Finset (Finset X)} {W R T Vx : Finset X}
    {touch : X → Finset Y} {base H : Finset Y}
    {N Rsv : Y → Finset Y} {b k : Y → ℕ}
    {C : Finset (Profile E Vx touch base)} {a : Profile E Vx touch base → ℕ}
    {U I : Type} [DecidableEq U] [Fintype U] {f g : Fb U}
    {u v n r m h j : ℕ}

theorem leaf (d : Face E Vx W R) (Z : Finset Y)
    (same : ∀ p ∈ C, p.ones ∩ W = R) (meet : ∀ p ∈ C, p.active ⊆ Z) :
    C.card ≤ 2^Z.card := count_at_leaf C d Z same meet

theorem complete (dom : R ⊆ Vx) (safe : ∀ e ∈ E, ¬ e ⊆ R) :
    ∃ p : Profile E Vx touch base, R ⊆ p.ones ∧ p.active = activate touch base R :=
  extend_ones touch base dom safe

theorem progress (e : Finset X) (p : e ∈ E) (s : ¬ e ⊆ R) (size : e.card ≤ 2) :
    ∃ i ∈ e \ R, 2*weight C a (insert i R) ≤ weight C a R :=
  raw_choice C a e p s size

theorem leave (s : Scan C a R r) (t : Triggers touch base R T n)
    (dom : T ⊆ Vx) (safe : ∀ e ∈ E, ¬ e ⊆ T) (all : ∀ p, p ∈ C) (d : Finset Y → ℕ)
    (bill : ∀ p ∈ C, d p.active + p.active.card ≤ a p) :
    2^(r+n+d (activate touch base T)) ≤ ∑ p ∈ C, 2^(a p) :=
  finish s t dom safe all d bill

theorem core (A S : Finset Y) (d : Packing A S N Rsv k) :
    ((A \ S).biUnion N).card ≤ ∑ i ∈ A, k i := d.core

theorem prepay (A S P : Finset Y) (d : Packing A S N Rsv k)
    (cover : ∀ i ∈ A, ∀ y ∈ N i, i ∈ P ∨ y ∈ P) :
    ∑ i ∈ P ∪ S, k i ≤ ∑ i ∈ P, (k i + 1) := d.fee cover

theorem force (A S P Q : Finset Y) (d : Ones N A Q) (z : forced N A Q ⊆ P ∪ S) :
    Q.card + A.card ≤ P.card + S.card := d.finish z

omit [DecidableEq Y] in
theorem path (A : Finset Y) (w : Y → ℕ) (d : Track H b n w m r)
    (sub : A ⊆ H) (done : ∀ i ∈ A, w i = 1) :
    m * (∏ i ∈ A, b i) * 2^r ≤ n := d.collect sub done

theorem share (i : U) (live : 0 < denom f i) (side : Bool) :
    V (atBit f i side)*V f ≤ denom f i * V (atBit f i side) := branch_share live side

theorem ratio (i : U) (c : Bool → ℕ) (live : 0 < denom f i) (total : c false+c true ≤ v) :
    ∃ z, 0 < V (atBit f i z) ∧ V (atBit f i z) ≤ V f ∧ c z*V f ≤ v*V (atBit f i z) :=
  choose_branch live total

omit [DecidableEq Y] in
theorem moments (L : Finset I) (M : I → Y → ℕ) (S : Finset Y)
    (nonzero : 0 < n) (columns : ∀ i ∈ S, ∑ l ∈ L, M l i = n)
    (rows : ∀ l ∈ L, ∑ i ∈ S, M l i ^ 4 * b i ≤ n ^ 4) :
    ∑ i ∈ S, b i ≤ L.card^4 := fourth L S M b nonzero columns rows

theorem peak (e B z : ℕ) (q : charged e B h z)
    (cut : B * 2^z ≤ 2*v) (fit : B ≤ v) (many : 2 ≤ h ∨ 2*B ≤ v) :
    2^(e+253) ≤ v^512 := ordinary q cut fit many

theorem large_fee (good : paidHere f n) (gain : 2*bank f ≤ bank g) (sub : V f ≤ V g) :
    2^(n+260) ≤ capital g := enlarged good gain sub

theorem bound {tag : U → U} (L : Finset I) (M : I → Profile E Vx touch base → ℕ)
    (pos : 0 < n) (large : 2 ≤ v) (tree : Counted tag g u L.card)
    (pruning : u ≤ v) (width : thin tag g 4)
    (total : ∀ p ∈ C, ∑ i ∈ L, M i p = n)
    (walks : ∀ i ∈ L, Row E Vx touch base N H k b n C a (M i))
    (singles : ∀ p ∈ C, ceilingTrace N H k b v p.active (a p))
    (space : v ≤ V f) (saved : ∀ i ∈ H, v < 2*b i → 2^(k i+260) ≤ capital f) :
    2^240 * (∑ p ∈ C, 2^(a p)) ≤ capital f :=
  graph_bound L M pos large tree pruning width total walks singles space saved

theorem paid (cap : 2^240 * u ≤ capital f) (plan : 2^j ≤ 2*u) :
    paidHere f (j+1) := from_weight cap plan

theorem result {t q : Direct.Fan.DT U} (pos : 1 ≤ n)
    (fresh : Direct.Fan.fresh t) (agree : t.run = q.run) (size : q.leaves ≤ 2^n)
    (cost : r ≤ 1 ∨ (0 < V t.run ∧ paidHere t.run r))
    (est : Predict (3*(512*n+m)) r t)
    {e : ℚ} (accuracy : (1/2:ℚ)^m ≤ e) :
    let d := 3*(512*n+m)
    (Direct.Fan.trim d t).leaves ≤ 2^d ∧
    Direct.Fan.loss (Direct.Fan.trim d t) q ≤ (Fintype.card (Input U) : ℚ) * e :=
  crop pos fresh agree size cost est accuracy

section
variable [Fintype Y] {g₁ : Y → Fb U} {S : Y → Finset U} {q : Fb Y}
    {A B : Finset Y}

theorem powerset (frame : Direct.Toll.Frame S g₁ q f r) (p : live f)
    (term : Direct.Toll.negative q A) (inc : B ⊆ A) (price : ∀ i ∈ B, 2 ≤ Direct.Crown.U false (g₁ i)) :
    B.powerset.card ≤ 2*V f := list_size frame p term inc price

theorem cover (frame : Direct.Toll.Frame S g₁ q f r) (p : live f)
    (term : Direct.Toll.negative q A) (price : ∀ i ∈ A, 2^(k i) ≤ Direct.Crown.U false (g₁ i)^512)
    (le : 2*V f ≤ 2^n) : (∑ i ∈ A, k i) ≤ 512*n := cover_fee frame p term price le

end
end CheckGraphGate

#print axioms CheckGraphGate.bound
#print axioms CheckGraphGate.result
