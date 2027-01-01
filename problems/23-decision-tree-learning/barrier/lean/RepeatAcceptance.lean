import Direct.RepeatLearn
import Direct.RepeatUnateResult
import Direct.RepeatCoinPathMass
import Direct.RepeatCutAccuracy
import Direct.RepeatPivotAccuracy
import Direct.RepeatMarkState

/-! Check the conclusions independently of the proof files. -/
open Finset UniformBarrier Direct.Repetition
open scoped Classical
noncomputable section
namespace CheckRepeat

variable {I : Type} [DecidableEq I] [Fintype I]

open Lists in
theorem lists {J A : Type} [Fintype J] (U : Finset A) (t : ℕ)
    (w : A → Fin t → J) (S : A → Fin t → Finset I)
    (p : A → Fin t → J → Finset I → ℝ) (l : Fin t → ℕ)
    (inj : ∀ a ∈ U, ∀ b ∈ U, (∀ h, w a h = w b h) → a = b)
    (past : ∀ a ∈ U, ∀ b ∈ U, ∀ h, (∀ k, k < h → w a k = w b k) → p a h = p b h)
    (nn : ∀ a ∈ U, ∀ h j x, 0 ≤ p a h j x)
    (budget : ∀ a ∈ U, ∀ h x, (∑ j, p a h j x) ≤ 1)
    (shrinks : ∀ a ∈ U, ∀ h k, h ≤ k → S a k ⊆ S a h)
    (ok : ∀ a ∈ U, ∀ h, 1 ≤ (2 : ℝ)^(l h) * avg (S a h) (p a h (w a h))) :
    U.card ≤ 2^(3 * Fintype.card I + 2 * ∑ h, l h) :=
  nested_lists I J A U t w S p l inj past nn budget shrinks ok

theorem common {A : Type} (f : Input I → Bool) (i : I) (U : Finset A)
    (S : A → Finset I) (z : A → Input I) {m D : ℕ}
    (width : ∀ u ∈ U, (S u).card ≤ D)
    (mass : ∀ u ∈ U, Fintype.card (Input I) ≤
      (Pivot.face (S u) (z u) ∩ Pivot.pivots f i).card * 2^(3*D))
    (share : m+2 ≤ D → ∀ u ∈ U, (Pivot.pivots f i).card ≤
      (Pivot.face (S u) (z u) ∩ Pivot.pivots f i).card * 2^(m+2)) :
    ∃ B : Finset I, B.card ≤ 5*D ∧ U.card ≤ 2^(2*D) *
      (U.filter fun u => (S u \ B).card ≤ min D (4*(m+2))).card :=
  Dense.pivotal_family f i U S z width mass share

open Cut Prune in
theorem skip (t : DT I) (M : Marking I) (D : ℕ) (τ : ℚ)
    (fr : Fresh t blank) (rate : 0 ≤ τ) :
    ∃ v, Trim t.run τ M blank blank D t v ∧ Fresh v blank ∧ depth v ≤ D ∧
      v.leaves ≤ t.leaves ∧ (∀ j, occurs j v ≤ occurs j t) ∧
      Supported (fun F i => F i = none ∧ τ ≤ influence t.run F i) blank v ∧
      Prune.dist t.run v.run ≤ (t.leaves : ℚ) / 2^D +
        markedSum t.run M blank t D / 2 + D * τ / 2 :=
  skipping_tests t M D τ fr rate

open Ledger in
theorem cap {D L s : ℕ} {ε : ℚ} {est : Finset I → Input I → I → ℚ}
    (t : UniformBarrier.Tree I) (m : ℕ) (size : t.leaves ≤ s)
    (pos : 1 ≤ s) (unit : ε ≤ 1) (scale : 16*s ≤ ε * 2^D)
    (length : 128*(D:ℚ)^2 ≤ ε * 2^L) (acc : Unate.Accurate t.run est D (Unate.eta D)) :
    (dictionary (Unate.Available est D m (Unate.tau D ε))).card ≤
      1 + 2 * (Fintype.card I)^2 * 2^(27*D + outside D m + 1 + 2 * outside D m * L) :=
  estimates_cap t m size pos unit scale length acc

open CoinPath in
theorem overlap (D : ℕ) (t : Cut.DT I) (p : Plan I) (f h : Input I → Bool) :
    total (billed D t p) (fun e =>
      (1/4 : ℝ)^e.prior * (1 + e.prior) * mass (errors f h) e.face) ≤
        4 * ((errors f h).card : ℝ) / Fintype.card (Input I) :=
  weighted_error D t p f h

open Seed Mark in
theorem forks {t u : Seed.DT I} {p : List (Frame I)} {Y F : Seed.Face I}
    {K : Input I → Prop} {x y z : Input I} {q : List I}
    (s : History K t u p Y F) (fr : Seed.Fresh t) (inc : Monotone t.run)
    (pre : Prechecked K t.run F q z) (nd : q.Nodup) (coords : ∀ i, i ∈ q ↔ Free i F)
    (hz : Fits F z) (hx : Fits F x) (hy : Fits F y) (change : t.run x ≠ t.run y) :
    Y.card ≤ spent p ∧ spent p ≤ height t :=
  s.bound fr inc pre nd coords hz hx hy change

open Pivot in
theorem missing {J V : Type} [Fintype J] [Nonempty J]
    {Q : J → Input I} {R : Bool → Finset (Finset I)} {m D r s e p q : ℕ}
    (pos : 0 < q) (unit : p ≤ q) (scale : 16*q*s ≤ p*2^D)
    (small : m < D) (miss : 64*q*r*D ≤ p*2^m)
    (acc : Accurate Q e) (bias : e*2^(4*D) ≤ Fintype.card (Input I)*Fintype.card J)
    (t : UniformBarrier.Tree I) (up : Monotone t.run) (size : t.leaves ≤ s)
    (cache : Cache Q R t.run) (prime : ∀ b T, T ∈ R b → PrimeRow t.run b T)
    {U : Finset V} {bit : V → I} {path : V → Finset I} {value : V → Input I}
    (nodes : U.card ≤ s) (short : ∀ v ∈ U, (path v).card ≤ D)
    (poor : ∀ v ∈ U, Poor (groups R (2*D)) (path v) (bit v) m)
    (read : ∀ i, (U.filter fun v => bit v = i).card ≤ r)
    (apart : ∀ v ∈ U, ∀ w ∈ U, bit v = bit w → v ≠ w →
      Disjoint (face (path v) (value v)) (face (path w) (value w))) :
    32*q*(∑ v ∈ U, (face (path v) (value v) ∩ pivots t.run (bit v)).card) ≤
      p * Fintype.card (Input I) :=
  poor_accuracy pos unit scale small miss acc bias t up size cache prime nodes short poor read apart

section
variable {B R J : Type} [LinearOrder B] [Fintype B] [Fintype J] [Nonempty J]

open Direct.Repetition.Filter in
theorem filterBound (G : Rows B R) (S : Finset R) (pairs : S.Nonempty)
    {δ : ℚ} (hδ : 0 < δ) {L : ℕ} (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L) (d : ℕ) :
    let w := fun _ : R => (1 : ℚ)
    let m := (S.card : ℚ)
    let A := allowed G w S (δ*m)
    let u := optimize G w d A S
    let v := optimize G w d univ S
    Legal A d u ∧ (A.card : ℚ) ≤ 2*L/δ ∧
      (meanPairs G S v : ℚ) ≤ meanPairs G S u ∧
      meanPairs G S u ≤ meanPairs G S v + m*d*δ :=
  minimum_increase G S pairs hδ width d

open Cut Pivot in
theorem batches {M : R → Finset B} {sign : R → Bool} {D : Finset R} {t : DT B}
    {Q : J → Input B} {r k s L n e : ℕ} {ε : ℚ}
    (force : Forcing M sign D t) (cap : ∀ i, occurs i t ≤ r)
    (acc : Accurate Q e) (cover : ∀ j, ∃ a ∈ D, Agrees (M a) (Q j) (fun _ => sign a))
    (cache : D.card ≤ s) (size : t.leaves ≤ s)
    (pos : 0 < k) (enough : 4*(r*L) ≤ 2^k) (eps : 0 ≤ ε)
    (width : (s : ℚ) / 2^L ≤ ε / 16)
    (disc : (2 : ℚ)^(n*(k+k)) * s * ((e : ℚ) /
      ((Fintype.card (Input B) : ℚ) * Fintype.card J)) ≤ ε / 16)
    (mass : (s : ℚ)^2 / 2^(n*k) ≤ ε / 4) :
    let o := train M sign D L k n
    Fresh o blank ∧ depth o ≤ n*(k+k) ∧ o.leaves ≤ 2^(n*(k+k)) ∧
      ((errors t o).card : ℚ) / Fintype.card (Input B) ≤ ε :=
  Cut.accuracy force cap acc cover cache size pos enough eps width disc mass
end

theorem accepted {A : Type} [LinearOrder A] [Fintype A]
    (J : Type) [DecidableEq J] [Fintype J] {s r D m L : ℕ} {ε : ℚ}
    (f : Input A → Bool) (u : Unate.IsUnate f)
    (w : ∃ t : Cut.DT A, t.run = f ∧ t.leaves ≤ s ∧ ∀ i, Cut.occurs i t ≤ r)
    (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m)
    (length : 128 * (D:ℚ)^2 ≤ ε * 2^L)
    (enough : 192 * (Fintype.card A + 1) * 2^(16*D) ≤ Fintype.card J) :
    2 * Fintype.card (J → Input A) ≤ 3 * (@Finset.filter _ (fun Q : J → Input A =>
      let h := Optimize.boundedLearn Q (f ∘ Q) s D m L ε
      Cut.Fresh h Cut.blank ∧ Cut.depth h ≤ D ∧ h.leaves ≤ s ∧
        ((univ.filter fun x => f x ≠ h.run x).card : ℚ) / Fintype.card (Input A) < ε)
          (fun _ => Classical.propDecidable _) univ).card :=
  Learn.from_examples J f u w pos eps unit scale popular length enough

end CheckRepeat

#print axioms CheckRepeat.lists
#print axioms CheckRepeat.common
#print axioms CheckRepeat.skip
#print axioms CheckRepeat.cap
#print axioms CheckRepeat.overlap
#print axioms CheckRepeat.forks
#print axioms CheckRepeat.missing
#print axioms CheckRepeat.filterBound
#print axioms CheckRepeat.batches
#print axioms CheckRepeat.accepted
