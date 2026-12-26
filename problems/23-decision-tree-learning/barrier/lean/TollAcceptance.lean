import Direct.TollCommon
import Direct.TollComplete
import Direct.TollLeader
import Direct.TollOuter
import Direct.TollPeaks
import Direct.TollPrivate
import Direct.TollArity
import Direct.TollMultiple

/-! Applications to arbitrary block functions, traces, maximal extensions
and tree comparators. No hidden optimal tree is an input to the plays. -/

open Finset UniformBarrier Direct Direct.Crown Direct.Toll
open scoped Classical
noncomputable section
namespace CheckToll

variable {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] {g : J → Fb I} {q : Fb J} {S : J → Finset I}
    {h : L → Fb I} {r : Fb L} {T : L → Finset I} {f G : Fb I} {p : J}
    {a : J → ℕ} {b : L → ℕ} {k u n m : ℕ}

omit [Fintype I] in
theorem coverage (E K : Finset (Finset I)) (A : Finset I) (valid : ∀ B ∈ K, fullSet E B)
    (has : K.Nonempty) (full : fullSet E A)
    (reach : ∀ B ∈ K, ∀ x ∉ B, ∀ C ⊆ B, minimalSet (faces E B x) C →
      ∃ W ∈ K, insert x (B \ C) ⊆ W) : A ∈ K :=
  Toll.complete K has valid reach full

omit [Fintype I] in
theorem stopped (K R E : Finset (Finset I)) (A : Finset I) (i : I)
    (reach : ∀ B ∈ R, minimalSet (faces E A i) B ∧
      ∃ W ∈ K, freeSet E W ∧ insert i (A \ B) ⊆ W) :
    R.card ≤ K.card := Toll.cap K R reach

theorem overlap {X Y Z : Type} {l : X → Y → Bool} {t : X → Z → Bool}
    {P : Z → Bool → Bool} {Q : Y → Bool → Bool} (d : Corners l t P Q)
    (left : ∃ y, varied (fun x => l x y)) (right : ∃ z, varied (fun x => t x z))
    (e : depends l) (j : depends t) :
    ∃ v w, varied w ∧
      (∀ x y, l x y = combine v (w x) (Q y (!v))) ∧
      (∀ x z, t x z = combine v (w x) (P z (!v))) ∧
      (∀ x y z, P z (l x y) = combine v (l x y) (P z (!v))) :=
  d.common left right e j

theorem inside {X : Type} (d : Bool → X → Bool) (Q : Bool → Fb I) (t : Bool)
    (ok : Internal d Q) (on : live (Q t)) :
    Q (!t) = Crown.flat (!t) ∧ ∀ x, d (!t) x = !t :=
  ⟨ok.other on,ok.pins on⟩

omit [Fintype J] in
theorem onePeak (c : J) (b : J → ℕ) (le : ∀ i, b i ≤ a i)
    (fit : incurs a p n) (height : ∀ i, b i ≤ b c) :
    incurs b c n := prefer_max le fit height

theorem unweighted (up : live q) (w : short q k) :
    (zeros q).card ≤ k * V q := w.bound up

theorem weighted (d : Frame S g q f k) :
    budget q (costs g) ≤ 2*k*V f := d.weighted

theorem start (d : Frame S g q f k) (fees : ∀ i, 2^(a i) ≤ U false (g i)^9) :
    total q ∅ a ≤ (2*k*V f)^9 := d.ninth fees

theorem deferred (d : Frame S g q f k) (off : a p = 0)
    (fees : ∀ i, i ≠ p → 2^(a i) ≤ U false (g i)^9) :
    reserve q p ∅ a * V (g p)^9 ≤ (2*k*V f)^9 :=
  d.preferred p off fees

theorem choose (Y Z : Finset J) (up : increasing q) (w : short q k)
    (v : possible q p Y Z) (secret : p ∉ Z) (on : q (forces Y Z) = true) (a : J → ℕ) :
    ∃ i, Focus q k p Y Z a i := get_focus up w v secret on a

theorem fallingPrice (Y Z : Finset J) (i : J) (d : Focus q k p Y Z a i)
    (positive : 0 < a i) :
    falling (2*k) (reserve q p Y a) (reserve q p Y (debit a i)) ∧
    falling (2*k) (reserve q p Y a) (reserve q p (insert i Y) a) :=
  ⟨d.paid positive,d.direct⟩

theorem finite (t : Episode q k p ∅ (univ.erase p) a n) (pos : 0 < k) :
    n ≤ limit k (reserve q p ∅ a) := t.cost pos

theorem ordinary (origin : Frame S g q f k) (qon : live q)
    (full : 2 ≤ V f) (charges : ∀ i, 2^(a i) ≤ U false (g i)^9)
    (trace : Play q k ∅ univ a n) :
    n ≤ allot k * rounds k (total q ∅ a) ∧ paid f (rounds k (total q ∅ a)) :=
  plain origin qon full charges trace

theorem without (origin : Frame S g q f k) (qon : live q)
    (full : 2 ≤ V f) (off : a p = 0)
    (prices : ∀ i, i ≠ p → 2^(a i) ≤ U false (g i)^9)
    (first : Episode q k p ∅ (univ.erase p) a n)
    (side : Frame T h r G k) (charges : ∀ j, 2^(b j) ≤ U false (h j)^9)
    (rest : Play r k ∅ univ b m)
    {A : Finset I} {y : Input I} (fix : slice f A y = G) :
    paid f (billed k (n+m)) :=
  released origin qon full off prices first side charges rest fix

theorem usingSlot (origin : Frame S g q f k) (qon : live q)
    (full : 2 ≤ V f) (off : a p = 0)
    (prices : ∀ i, i ≠ p → 2^(a i) ≤ U false (g i)^9)
    (first : Episode q k p ∅ (univ.erase p) a n)
    (side : Frame T h r G k) (charges : ∀ j, 2^(b j) ≤ U false (h j)^9)
    (rest : Play r k ∅ univ b m)
    {A : Finset I} {x y : Input I} {c : Bool}
    (meet : Split (S p) (g p) (meetSides G) (slice f A y))
    (gap : Span (S p) (g p) f c x) (fee : good (g p) u) :
    paid f (u + billed k (n+m)) :=
  retained origin qon full off prices first side charges rest meet gap fee

theorem scaleSound (j c v w : ℕ) (pos : 0 < k)
    (head : v ≤ scale k^(n+1)*c) (side : w ≤ scale k^n*j) :
    v+w ≤ scale k^(n+1) * (c+billed k j) := pay_level pos head side

theorem accuracy {j r : ℕ} {t u : Fan.DT I} (p : 0 < k) (pos : 0 < n)
    (fresh : Fan.fresh t) (agree : t.run = u.run) (size : u.leaves ≤ 2^n)
    (cost : good t.run r) (below : j ≤ m)
    {a : ℕ} (est : Predict (3*(scale k^m * (9*n)+a)) (scale k^j * r) t)
    {e : ℚ} (accuracy : (1/2:ℚ)^a ≤ e) :
    let d := 3*(scale k^m * (9*n)+a)
    (Fan.trim d t).leaves ≤ 2^d ∧
    Fan.loss (Fan.trim d t) u ≤ (Fintype.card (Input I) : ℚ) * e :=
  Toll.uniform p pos fresh agree size cost below est accuracy

theorem margin (d : Frame S g q f k) :
    budget q (costs g) ≤ k * U false f := d.improved

theorem priced (d : Frame S g q f k) (prices : Finset J → ℕ)
    (lo : ∀ A, positiveTerm q A → ∃ w : J → ℕ, (∑ i ∈ A, w i ≤ m) ∧
      ∀ N ∈ zeros q, ∀ i : J, A ∩ N = {i} → prices N ≤ w i) :
    (∑ N ∈ zeros q, (∏ i ∈ N, U false (g i)) * prices N) ≤ m * U false f :=
  d.local_bound lo

theorem arbitrary (d : Frame S g q f k) (prices : Finset J → ℕ)
    (rate : capacity q prices m) (exactTree : Ch f n) :
    value prices q (costs g) ≤ m * (2*n) := d.one_sign rate exactTree

omit [Fintype J] in
theorem lowerBudget (prices : Finset J → ℕ) (enough : capacity q prices n)
    (e : atBit q p false = Crown.flat false) :
    capacity (atBit q p true) (Toll.up prices p) (n - prices {p}) :=
  enough.spend e

theorem admissible (u : J → ℕ) (top : ∀ i, u i ≤ n) :
    (∃ M, separate q M ∧ heightOk u M n) ↔ separate q (tallest u n) :=
  peak_iff top

theorem single (A Y : Finset J) (inc : increasing q) (ok : separate q A)
    (off : q (forces Y ∅) = false) (on : q (forces Y A) = true) :
    ∃ i ∈ A, ∀ x, limited A Y x → (∀ j ∈ Y, x j = true) → q x = x i :=
  choose_projection inc ok off on

omit [Fintype J] in
theorem simultaneous (P : Finset I) (A : Finset J) (d : Independent S g)
    (exposes : ∀ i ∈ A, ∃ z, slice f P z = g i) (raw : Ch f n) :
    (∑ i ∈ A, V (g i)) ≤ n := selections.additive d exposes raw

theorem keep (Z : Finset J) (history : Reaches q k p ∅ Z a n) (frozen : p ∉ Z) :
    ∃ w, 2^(a p) ≤ w ∧ Balance (2*k) (total q ∅ a) n w :=
  history.balance frozen

theorem eligible (Z A : Finset J) (P B C : Finset I) (x y : Input I)
    (j : J) (u : J → ℕ) (t : ℕ) (trial : Frame S g q (slice f B x) k)
    (pk : 0 < k) (big : 2 ≤ V f) (copies : selections P f A g)
    (fees : ∀ i ∈ A, good (g i) (u i)) (chosen : j ∈ A)
    (member : p ∈ A) (greatest : u p ≤ u j)
    (exception : p = j → ∃ c z, Span (S j) (g j) f c z)
    (prices : ∀ i, 2^(a i) ≤ U false (g i)^9) (hold : a p = u p - 1)
    (history : Reaches q k p ∅ Z a n) (off : p ∉ Z)
    (side : Frame T h r G k) (charges : ∀ i, 2^(b i) ≤ U false (h i)^9)
    (meeting : Split (S p) (g p) (meetSides G) (slice f C y)) (pin : t ≤ 1) :
    paid f (u p + billed k (t+n+limit k (total r ∅ b))) :=
  marked_exit trial pk big copies fees chosen member greatest exception prices hold
    history off side charges meeting pin

theorem freeExit (Z : Finset J) (B C : Finset I) (x y : Input I) (t : ℕ)
    (trial : Frame S g q (slice f B x) k) (pk : 0 < k) (big : 2 ≤ V f)
    (prices : ∀ i, 2^(a i) ≤ U false (g i)^9) (history : Play q k ∅ Z a n)
    (side : Frame T h r (slice f C y) k) (charges : ∀ i, 2^(b i) ≤ U false (h i)^9)
    (pin : t ≤ 1) :
    paid f (billed k (t+n+limit k (total r ∅ b))) :=
  plain_exit trial pk big prices history side charges pin

#print axioms admissible
#print axioms single
#print axioms simultaneous
#print axioms keep
#print axioms eligible
#print axioms freeExit
#print axioms priced
#print axioms arbitrary
#print axioms coverage
#print axioms overlap
#print axioms weighted
#print axioms deferred
#print axioms without
#print axioms usingSlot
#print axioms accuracy

end CheckToll
