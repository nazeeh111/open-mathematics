import Direct.ExplainPath
import Direct.ExplainRobust
import Direct.ExplainPins
import Direct.ExplainBlocks
import Direct.ExplainFrequency
import Direct.ExplainNarrow
import Direct.ExplainPlane
import Direct.ExplainPopular
import Direct.ExplainSeparated
import Direct.ExplainSingle
import Direct.ExplainSurvivors
import Direct.ExplainTail

/-! Independent checks for support leakage, extraction over any field,
the two short-description algorithms and the finite decoding interface. -/

open Finset Direct.Band Direct.Explain
open scoped Classical
noncomputable section
namespace CheckDescriptions

variable {I J E K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype E] [Field K] {S : Finset I} {T : Finset J}
  {p : Finset I → Finset J → K} {t d : ℕ} {U : Table I E}

omit [Fintype E] in
theorem algorithm (a : Walk.Depth I) (degree : totalBelow (d+1) p)
    (nonzero : ∃ X Z, p X Z ≠ 0) (l : ℕ) :
    2^l * Walk.failure a p d l ∅ ≤ Fintype.card I :=
  Walk.walk_bound a degree nonzero l

omit [Fintype E] in
theorem one_round (a : Walk.Depth I) (degree : totalBelow (d+1) p) (ok : live p S) :
    Walk.remain p S * 2^S.card ≤
      (Walk.remain p S - Walk.round a p (Walk.remain p) d S) * (4*2^d) :=
  Walk.drift a ok degree

omit [Fintype E] in
theorem one_step (degree : totalBelow (d+1) p) (ok : live p S) :
    size I * size J ≤ (∑ Z, (samples p S Z).card) * 2^(d+1-1-S.card) :=
  ok.frequency degree

theorem exposure (thin : U.Thin t) (top : Top p S T) (lt : S.card < t)
    (m : Map J Bool) (b : Bool) :
    (U.misses S).card * size I * size J ≤
      U.leakage p m b * 2^(2+t+S.card+T.card) :=
  thin.leak top lt m b

theorem recovered (thin : U.Thin t) (degree : totalBelow t p)
    (liveCell : ∃ X Z, p X Z ≠ 0) (m : Map J Bool) (b : Bool)
    (good : U.leakage p m b * 4^t ≤ size I * size J) :
    ∃ S T, Top p S T ∧ S.card + T.card < t ∧ (U.misses S).card ≤ 2 :=
  thin.obtain_hit degree liveCell (m := m) (b := b) good

variable {M G L P B : Type} [Fintype M] [Fintype G] [Nonempty G] [Fintype L] [Nonempty L]
  [DecidableEq B] {s : ℕ} {V : Table I M}

omit [Fintype I] [Fintype E] in
theorem extends_three (a : Plane.Local U V G L P s 3) (short : S.card ≤ s)
    {e : E} (miss : Disjoint (U.B e) S) :
    3 ≤ (V.misses S).card := a.many S short miss

theorem project (a : Plane.Local U V G L P s 3) {R : E → Finset B} {C : I → Finset B}
    (charge : U.Charges R C) (enough : t ≤ s) (thin : V.Thin t)
    (degree : totalBelow t p) (m : Map J Bool) (b : Bool) (good : V.Accurate t p m b)
    (answer : Walk.answer p S) :
    ∃ T, Table.covers R T ∧ T.card ≤ 2*S.card ∧ T.card < 2*t :=
  a.answer charge enough thin degree good answer

theorem blocks {k b : ℕ} {x : ℕ → ℕ} (pos : 0 < k)
    (step : ∀ i, 8*k*x (i+1) + 7*x i ≤ 8*k*x i)
    (start : x 0 < 2^b) : x (k*b) = 0 :=
  Short.clear_blocks pos step start

theorem tail (u : ℕ) :
    (univ.filter fun V : Finset (Fin (16*u)) => 12*u ≤ V.card).card * 4^u ≤ 2^(16*u) :=
  Short.tail u

omit [Fintype E] in
theorem six (tree : UniformBarrier.Tree I) (rows : Finset E)
    (tag : E → UniformBarrier.Input I) (A : E → Finset I)
    (C : Finset (UniformBarrier.Input I)) (num : rows.card = 6)
    (thin : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → 256 * (A i ∩ A j).card ≤ t)
    (amount : ∀ X ∈ C, ∀ e ∈ rows, t ≤ 2*((tree.tested X) ∩ A e).card)
    (keep : ∀ X ∈ C, ∀ e ∈ rows, ∀ i ∈ A e, i ∈ tree.tested X → X i = tag e i) :
    C.card * 2^(3*t-t/16) ≤ Fintype.card (UniformBarrier.Input I) :=
  Short.six_cost tree rows A tag C num thin amount keep

omit [Fintype E] [Fintype I] in
theorem small (pos : 0 < t) (rows : Finset E) (pin : Finset I) (A : E → Finset I)
    (cut : pin.card ≤ 16*t)
    (width : ∀ i ∈ rows, (A i).card = t)
    (thin : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → 256 * (A i ∩ A j).card ≤ t)
    (narrow : ∀ i ∈ rows, 2*(A i \ pin).card ≤ t) :
    rows.card ≤ 85 := Short.survivors pos rows pin A cut width thin narrow


theorem weighted_recovery {k : ℕ} (a : Plane.Local U V G L P s k)
    {R : E → Finset B} {C : I → Finset B}
    (charge : U.Charges R C) (enough : d ≤ s) (thin : V.Thin t)
    (degree : totalBelow (d+1) p) (smallDegree : d < t)
    (m : Map J Bool) (b : Bool)
    (good : V.leakage p m b * 2^(2+t+d) < k * (size I * size J))
    (ok : Walk.answer p S) :
    S.card ≤ d ∧ (V.misses S).card < k ∧
    ∃ Y, Table.covers R Y ∧ Y.card ≤ 2*S.card :=
  a.robust (m := m) (b := b) enough thin charge degree smallDegree good ok

omit [Fintype M] [Fintype I] in
theorem decode_path {q k : ℕ} (a : Plane.Local U V G L P s q)
    {R : E → Finset B} {C : I → Finset B}
    (charge : U.Charges R C)
    (costG : (k+2)*s < Fintype.card G*k*(a.u+1))
    (costL : (k+2)*s*a.q ≤ Fintype.card G*(Fintype.card L*a.v))
    (witness : ∀ e g l j, ∀ D ⊆ a.W g, D.card ≤ a.u →
      ∃ i, ∀ x ∈ V.B i, x ∈ U.B e ∨ x ∈ a.guard e g l j ∨
        (x ∈ a.W g ∧ x ∉ D ∧ x ∈ V.tag i))
    (Z : Finset I) (small : S.card ≤ 2*s) (few : Z.card ≤ s)
    (bad : ∀ i, ∃ x ∈ V.B i, x ∈ S ∧ (x ∈ Z ↔ x ∈ V.tag i)) :
    ∃ T, Table.covers R T ∧ T.card ≤ 4*s :=
  a.path charge costG costL witness S Z small few bad

omit [Fintype E] in
theorem short_pin (A : E → Finset I) (rows : Finset E)
    (few : (∑ e ∈ rows, (Fintype.card I - (A e).card)^d) < Fintype.card I ^ d) :
    ∃ T : Finset I, T.card ≤ d ∧ (∀ i ∈ T, ∃ e ∈ rows, i ∈ A e) ∧
      ∀ e ∈ rows, ∃ i ∈ T, i ∈ A e :=
  Short.pin A rows d few

#print axioms weighted_recovery
#print axioms decode_path
#print axioms short_pin
#print axioms algorithm
#print axioms one_round
#print axioms one_step
#print axioms exposure
#print axioms recovered
#print axioms extends_three
#print axioms project
#print axioms blocks
#print axioms tail
#print axioms six
#print axioms small
end CheckDescriptions
