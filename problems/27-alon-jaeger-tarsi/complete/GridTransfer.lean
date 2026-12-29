import Duality
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# From a surviving product to affine witnesses

The combinatorial Nullstellensatz transfers a coefficient below the truncation
bound to a point on the full grid. The row set can be rectangular. We keep
the input and output exclusions separate throughout.
-/

noncomputable section
namespace AJT.GridTransfer
open MvPolynomial Finset AJT.WangYang
attribute [local instance] primeFive

variable {I J K : Type} [Field K]

/-- The degree-`d` part of `Q` is `P`, with no terms of greater degree. -/
structure TopPart (P Q : MvPolynomial J K) (d : ℕ) : Prop where
  homogeneous : P.IsHomogeneous d
  bound : Q.totalDegree ≤ d
  eq : ∀ e : J →₀ ℕ, e.degree = d → coeff e Q = coeff e P

namespace TopPart

variable {P Q R S : MvPolynomial J K} {d n : ℕ}

lemma mul (h : TopPart P Q d) (g : TopPart R S n) :
    TopPart (P * R) (Q * S) (d + n) := by
  classical
  refine ⟨h.homogeneous.mul g.homogeneous,
    (totalDegree_mul ..).trans (Nat.add_le_add h.bound g.bound), ?_⟩
  intro a ha
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨b,c⟩ bc
  have e : b + c = a := mem_antidiagonal.mp bc
  rw [← e, map_add] at ha
  change coeff b Q * coeff c S = coeff b P * coeff c R
  by_cases hb : d < b.degree
  · rw [coeff_eq_zero_of_totalDegree_lt (h.bound.trans_lt hb),
      h.homogeneous.coeff_eq_zero hb.ne', zero_mul, zero_mul]
  by_cases hc : n < c.degree
  · rw [coeff_eq_zero_of_totalDegree_lt (g.bound.trans_lt hc),
      g.homogeneous.coeff_eq_zero hc.ne', mul_zero, mul_zero]
  rw [h.eq b (by omega), g.eq c (by omega)]

lemma shift (h : P.IsHomogeneous 1) (a : K) : TopPart P (P - C a) 1 := by
  refine ⟨h, (totalDegree_sub ..).trans (max_le h.totalDegree_le (by simp)), ?_⟩
  intro e he
  have lt : (C a : MvPolynomial J K).totalDegree < e.degree := by simp [he]
  rw [coeff_sub, coeff_eq_zero_of_totalDegree_lt lt, sub_zero]

lemma prod (L : I → MvPolynomial J K) (h : ∀ i, (L i).IsHomogeneous 1)
    (a : I → K) (s : Finset I) :
    TopPart (∏ i ∈ s, L i) (∏ i ∈ s, (L i - C (a i))) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, card_empty]
    exact ⟨isHomogeneous_one _ _, le_of_eq totalDegree_one, fun _ _ => rfl⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, add_comm]
    exact (shift (h i) (a i)).mul ih

lemma survives (h : TopPart P Q d) {q : ℕ} (nz : ¬ Killed q P) :
    ∃ e : J →₀ ℕ, (∀ j, e j < q) ∧ coeff e Q ≠ 0 ∧ Q.totalDegree = e.degree ∧
      e.degree = d := by
  unfold Killed at nz
  push Not at nz
  obtain ⟨e,he,hp⟩ := nz
  have hd : e.degree = d := by
    by_contra hn
    exact hp (h.homogeneous.coeff_eq_zero hn)
  have hq : coeff e Q ≠ 0 := by rwa [h.eq e hd]
  exact ⟨e, he, hq, le_antisymm (h.bound.trans_eq hd.symm)
    (le_of_not_gt fun lt => hq (coeff_eq_zero_of_totalDegree_lt lt)), hd⟩

lemma nonzero [Finite J] [Fintype K] (h : TopPart P Q d)
    (nz : ¬ Killed (Fintype.card K) P) :
    ∃ x : J → K, eval x Q ≠ 0 := by
  obtain ⟨e,he,hq,hd,_⟩ := h.survives nz
  obtain ⟨x,_,hx⟩ := combinatorial_nullstellensatz_exists_eval_nonzero Q e hq hd
    (fun _ => univ) (by simpa only [card_univ] using he)
  exact ⟨x,hx⟩

end TopPart

variable [Fintype I] [Fintype J]

/-- The set of simultaneous witnesses for the two lists of exclusions. -/
def allowed (A : I → J → K) (a : J → K) (b : I → K) : Set (J → K) :=
  {x | (∀ j, x j ≠ a j) ∧ ∀ i, ∑ j, A i j * x j ≠ b i}

/-- The polynomial with nonzero locus exactly the allowed set. -/
def shifted (A : I → J → K) (a : J → K) (b : I → K) : MvPolynomial J K :=
  (∏ j, (X j - C (a j))) * ∏ i, (lin (A i) - C (b i))

lemma shifted_top (A : I → J → K) (a : J → K) (b : I → K) :
    TopPart ((∏ j, X j) * ∏ i, lin (A i)) (shifted A a b)
      (Fintype.card J + Fintype.card I) := by
  have hl (i : I) : (lin (A i)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  exact (TopPart.prod X (isHomogeneous_X K) a univ).mul
    (TopPart.prod (fun i => lin (A i)) hl b univ)

lemma eval_shifted (A : I → J → K) (a : J → K) (b : I → K) (x : J → K) :
    eval x (shifted A a b) ≠ 0 ↔ x ∈ allowed A a b := by
  simp only [shifted, map_mul, map_prod, map_sub, map_sum, eval_X, eval_C, lin,
    mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_true_left, sub_ne_zero,
    allowed, Set.mem_ofPred_eq]

/-- Rectangular affine avoidance over any finite field. -/
theorem avoid_field [Fintype K] (A : I → J → K)
    (h : ¬ Killed (Fintype.card K) ((∏ j, X j) * ∏ i, lin (A i)))
    (a : J → K) (b : I → K) : ∃ x, x ∈ allowed A a b := by
  obtain ⟨x,hx⟩ := (shifted_top A a b).nonzero h
  exact ⟨x, (eval_shifted _ _ _ _).mp hx⟩

/-- The fifth-power test suffices with no rank assumptions on the rows. -/
theorem avoid (A : I → J → F)
    (h : ¬ Killed 5 ((∏ j, X j) * ∏ i, lin (A i)))
    (a : J → F) (b : I → F) :
    ∃ x : J → F, (∀ j, x j ≠ a j) ∧ ∀ i, ∑ j, A i j * x j ≠ b i :=
  avoid_field A (by rwa [ZMod.card]) a b

/-- A single further surviving row avoids any one affine equation. -/
theorem avoid_extra (A : I → J → F) (v : J → F)
    (h : ¬ Killed 5 (((∏ j, X j) * ∏ i, lin (A i)) * lin v))
    (a : J → F) (b : I → F) (c : F) :
    ∃ x ∈ allowed A a b, ∑ j, v j * x j ≠ c := by
  have hl : (lin v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  obtain ⟨x,hx⟩ := ((shifted_top A a b).mul (TopPart.shift hl c)).nonzero
    (by rwa [ZMod.card])
  rw [map_mul, mul_ne_zero_iff, eval_shifted] at hx
  exact ⟨x,hx.1,by simpa only [lin, map_sub, map_sum, map_mul, eval_C, eval_X,
    sub_ne_zero] using hx.2⟩

/-- The extra row can be any nonzero linear form. -/
def survives_extra (A : I → J → F) : Prop :=
  ∀ v : J → F, v ≠ 0 → ¬ Killed 5 (((∏ j, X j) * ∏ i, lin (A i)) * lin v)

/-- Evaluation of an affine form, with its constant coefficient listed first. -/
def affineEval (T : Set (J → F)) : (F × (J → F)) →ₗ[F] (T → F) where
  toFun p x := p.1 + ∑ j, p.2 j * x.val j
  map_add' p q := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r p := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

variable [Nonempty J]

lemma survives_extra.base {A : I → J → F} (h : survives_extra A) :
    ¬ Killed 5 ((∏ j, X j) * ∏ i, lin (A i)) :=
  fun hp => h 1 one_ne_zero (hp.mul _)

/-- The restrictions of affine forms to the allowed set determine all their
coefficients, even when the row system has more rows than columns. -/
theorem affine_injective (A : I → J → F) (h : survives_extra A)
    (a : J → F) (b : I → F) : Function.Injective (affineEval (allowed A a b)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨c,v⟩ hp
  have hz (x : J → F) (hx : x ∈ allowed A a b) : c + ∑ j, v j * x j = 0 :=
    congrFun hp ⟨x,hx⟩
  have hv : v = 0 := by
    by_contra hn
    obtain ⟨x,hx,hv⟩ := avoid_extra A v (h v hn) a b (-c)
    exact hv (eq_neg_of_add_eq_zero_right (hz x hx))
  subst v
  obtain ⟨x,hx⟩ := avoid A h.base a b
  have hc : c = 0 := by simpa using hz x hx
  subst c
  rfl

omit [Fintype J] [Nonempty J] in
private lemma expand [DecidableEq I] (L : (I → F) →ₗ[F] F) (f : I → F) :
    (∑ i, L (Pi.single i 1) * f i) = L f := by
  have ef : (∑ i, f i • (Pi.single i 1 : I → F)) = f := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, if_true]
  calc
    _ = L (∑ i, f i • (Pi.single i 1 : I → F)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul, mul_comm])
    _ = L f := congrArg L ef

open scoped Classical

/-- Every ambient vector is an affine combination of allowed witnesses. -/
theorem affine_span [DecidableEq J] (A : I → J → F) (h : survives_extra A)
    (a : J → F) (b : I → F) (y : J → F) :
    ∃ c : allowed A a b → F, ∑ x, c x = 1 ∧ ∑ x, c x • x.val = y := by
  classical
  let T := allowed A a b
  obtain ⟨g,hg⟩ := (affineEval T).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (affine_injective _ h _ _))
  let u : T → J → F := fun x => x.val
  let L : (T → F) →ₗ[F] F :=
    (LinearMap.proj (⟨y, Set.mem_univ _⟩ : (Set.univ : Set (J → F)))).comp
      ((affineEval Set.univ).comp g)
  let c : T → F := fun x => L (Pi.single x 1)
  have rep (p : F × (J → F)) :
      (∑ x : T, c x * (p.1 + ∑ j, p.2 j * u x j)) = p.1 + ∑ j, p.2 j * y j := by
    change (∑ x : T, L (Pi.single x 1) * affineEval T p x) = _
    rw [expand]
    have hg' : g (affineEval T p) = p := LinearMap.congr_fun hg p
    change (g (affineEval T p)).1 + ∑ j, (g (affineEval T p)).2 j * y j = _
    rw [hg']
  refine ⟨c, ?_, ?_⟩
  · simpa using rep (1,0)
  · funext j
    rw [sum_apply]
    simpa [u, Pi.single_apply, ite_mul] using rep (0, Pi.single j 1)

/-- The dimension bound on the number of witnesses. -/
theorem affine_card [DecidableEq J] (A : I → J → F) (h : survives_extra A) (a : J → F) (b : I → F) :
    Fintype.card J + 1 ≤ Fintype.card (allowed A a b) := by
  have hcard := Fintype.card_le_of_injective _ (affine_injective A h a b)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_succ'] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp hcard

/-- Label the new row by `none`, retaining all old labels as `some i`. -/
def appendRow (A : I → J → F) (v : J → F) : Option I → J → F
  | none => v
  | some i => A i

omit [Nonempty J] in
theorem extra_of_appendRow (A : I → J → F)
    (h : ∀ v : J → F, v ≠ 0 →
      ¬ Killed 5 ((∏ j, X j) * ∏ i, lin (appendRow A v i))) : survives_extra A := by
  intro v hv
  specialize h v hv
  rw [Fintype.prod_option, mul_comm (lin (appendRow A v none)), ← mul_assoc] at h
  exact h

omit [Nonempty J] in
/-- A concrete hypothesis in terms of one top coefficient for each augmented
relation matrix. No length or rank hypothesis is needed. -/
theorem extra_of_certificates [DecidableEq J] [DecidableEq I] (A : I → J → F)
    (h : ∀ v : J → F, v ≠ 0 →
      ∃ s : Finset ((J ⊕ Option I) × Fin 3),
        coeff (fours (Option I))
          (∏ j ∈ s, lin (fun i => copies (graph (appendRow A v)) i j)) ≠ 0) :
    survives_extra A := by
  apply extra_of_appendRow
  intro v hv
  obtain ⟨s,hs⟩ := h v hv
  exact graded _ s hs

section Count

/- The box of multiples is formed using the graded lexicographic leader
after dropping every term beyond truncation. Thus multiplying by another
polynomial cannot create interference from the discarded terms. -/

variable {I J K : Type} [Field K]

private def trim (q : ℕ) (Q : MvPolynomial J K) : MvPolynomial J K :=
  ∑ e ∈ Q.support with (∀ j, e j < q), monomial e (coeff e Q)

private lemma coeff_trim (q : ℕ) (Q : MvPolynomial J K) (e : J →₀ ℕ) :
    coeff e (trim q Q) = if (∀ j, e j < q) then coeff e Q else 0 := by
  unfold trim
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_filter, mem_support_iff]
  by_cases he : coeff e Q = 0 <;> simp [he]

private lemma trim_killed (q : ℕ) (Q : MvPolynomial J K) :
    Killed q (Q - trim q Q) := by
  intro e he
  rw [coeff_sub, coeff_trim, if_pos he, sub_self]

private lemma trim_le (q : ℕ) (Q : MvPolynomial J K) :
    (trim q Q).totalDegree ≤ Q.totalDegree := by
  apply Finset.sup_mono
  intro e he
  rw [mem_support_iff, coeff_trim] at he
  split at he
  · exact mem_support_iff.mpr he
  · exact False.elim (he rfl)

variable [Fintype J]

private def expOf {r : J → ℕ} (i : ∀ j, Fin (r j)) : J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (i j).val)

private lemma expOf_inj (r : J → ℕ) : Function.Injective (@expOf J _ r) := by
  intro i k h
  funext j
  exact Fin.ext (DFunLike.congr_fun h j)

private def boxPoly (r : J → ℕ) (f : (∀ j, Fin (r j)) → K) : MvPolynomial J K :=
  ∑ i, monomial (expOf i) (f i)

private lemma boxPoly_inj (r : J → ℕ) :
    Function.Injective (boxPoly (K := K) r) := by
  have c (f : (∀ j, Fin (r j)) → K) (i : ∀ j, Fin (r j)) :
      coeff (expOf i) (boxPoly r f) = f i := by
    rw [boxPoly, coeff_sum, Finset.sum_eq_single i]
    · simp [coeff_monomial]
    · intro j _ hn
      rw [coeff_monomial, if_neg ((expOf_inj r).ne hn)]
    · simp
  intro f g h
  funext i
  rw [← c f i, h, c]

private lemma boxPoly_outside (r : J → ℕ) (f : (∀ j, Fin (r j)) → K)
    (e : J →₀ ℕ) (j : J) (he : r j ≤ e j) :
    coeff e (boxPoly r f) = 0 := by
  rw [boxPoly, coeff_sum]
  apply sum_eq_zero
  intro i _
  have hn : expOf i ≠ e := by
    intro h
    rw [← h] at he
    exact (not_le_of_gt (i j).isLt) he
  rw [coeff_monomial, if_neg hn]

variable [Fintype K]

open MonomialOrder in
private lemma product_witness [LinearOrder J] (Q : MvPolynomial J K)
    (ht : trim (Fintype.card K) Q ≠ 0)
    (hd : Q.totalDegree ≤ (trim (Fintype.card K) Q).totalDegree)
    (P : MvPolynomial J K) (hp : P ≠ 0)
    (h : ∀ j, (degLex.degree (trim (Fintype.card K) Q) + degLex.degree P) j <
      Fintype.card K) :
    ∃ x : J → K, eval x Q ≠ 0 ∧ eval x P ≠ 0 := by
  let T := trim (Fintype.card K) Q
  let e := degLex.degree T + degLex.degree P
  have nz : coeff e (T * P) ≠ 0 := by
    dsimp only [e]
    rw [← MonomialOrder.degree_mul ht hp]
    change degLex.leadingCoeff (trim (Fintype.card K) Q * P) ≠ 0
    rw [MonomialOrder.leadingCoeff_mul]
    exact mul_ne_zero (MonomialOrder.leadingCoeff_ne_zero_iff.mpr ht)
      (MonomialOrder.leadingCoeff_ne_zero_iff.mpr hp)
  have nz' : coeff e (Q * P) ≠ 0 := by
    have he := (trim_killed (Fintype.card K) Q).mul P e h
    rw [sub_mul, coeff_sub] at he
    rw [sub_eq_zero.mp he]
    exact nz
  have heq : (Q * P).totalDegree = e.degree := by
    apply le_antisymm _ (le_of_not_gt fun lt => nz' (coeff_eq_zero_of_totalDegree_lt lt))
    change (Q * P).totalDegree ≤ (degLex.degree T + degLex.degree P).degree
    rw [map_add, degree_degLexDegree, degree_degLexDegree]
    exact (totalDegree_mul ..).trans (Nat.add_le_add_right hd _)
  obtain ⟨x,_,hx⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (Q * P) e nz' heq
    (fun _ => univ) (by simpa only [card_univ] using h)
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨x,hx⟩

open MonomialOrder in
private lemma product_bound [LinearOrder J] (Q : MvPolynomial J K)
    (ht : trim (Fintype.card K) Q ≠ 0)
    (hd : Q.totalDegree ≤ (trim (Fintype.card K) Q).totalDegree)
    (S : Set (J → K)) [Fintype S] (hs : ∀ x, eval x Q ≠ 0 → x ∈ S) :
    ∏ j, (Fintype.card K - degLex.degree (trim (Fintype.card K) Q) j) ≤
      Fintype.card S := by
  let T := trim (Fintype.card K) Q
  let d := degLex.degree T
  let r := fun j => Fintype.card K - d j
  let φ : ((∀ j, Fin (r j)) → K) → S → K := fun f x => eval x.val (boxPoly r f)
  have hp : Function.Injective φ := by
    intro f g hfg
    by_contra hn
    let P := boxPoly r f - boxPoly r g
    have hn' : P ≠ 0 := sub_ne_zero.mpr ((boxPoly_inj r).ne hn)
    have hb (j : J) : (d + degLex.degree P) j < Fintype.card K := by
      have hsmall : degLex.degree P j < r j := by
        by_contra! he
        have hz : coeff (degLex.degree P) P ≠ 0 :=
          MonomialOrder.leadingCoeff_ne_zero_iff.mpr hn'
        apply hz
        unfold P
        rw [coeff_sub, boxPoly_outside r f _ j he,
          boxPoly_outside r g _ j he, sub_self]
      rw [Finsupp.add_apply]
      dsimp only [r] at hsmall
      omega
    obtain ⟨x,hx,hp⟩ := product_witness Q ht hd P hn' hb
    have eq : eval x (boxPoly r f) = eval x (boxPoly r g) := congrFun hfg ⟨x,hs x hx⟩
    apply hp
    unfold P
    rw [map_sub, eq, sub_self]
  have hc := Fintype.card_le_of_injective φ hp
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_pi] at hc
  simp only [Fintype.card_fin] at hc
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hc

/-- A surviving top coefficient guarantees a count from a possibly different
top monomial. This form also bounds the support of nonconstant multipliers. -/
theorem support_bound (Q : MvPolynomial J K) (e : J →₀ ℕ)
    (he : ∀ j, e j < Fintype.card K) (hq : coeff e Q ≠ 0)
    (hd : Q.totalDegree = e.degree)
    (S : Set (J → K)) [Fintype S] (hs : ∀ x, eval x Q ≠ 0 → x ∈ S) :
    ∃ d : J →₀ ℕ, d.degree = Q.totalDegree ∧ (∀ j, d j < Fintype.card K) ∧
      coeff d Q ≠ 0 ∧ ∏ j, (Fintype.card K - d j) ≤ Fintype.card S := by
  let : LinearOrder J := LinearOrder.lift' _ (Fintype.equivFin J).injective
  let T := trim (Fintype.card K) Q
  have he' : coeff e T ≠ 0 := by
    unfold T
    rwa [coeff_trim, if_pos he]
  have ht : T ≠ 0 := by
    intro hz
    rw [hz, coeff_zero] at he'
    exact he' rfl
  have hdeg : T.totalDegree = Q.totalDegree := by
    apply le_antisymm (trim_le _ _)
    rw [hd]
    exact le_of_not_gt fun lt => he' (coeff_eq_zero_of_totalDegree_lt lt)
  let d := MonomialOrder.degLex.degree T
  have hn : coeff d T ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mpr ht
  have hl : ∀ j, d j < Fintype.card K := by
    by_contra no
    unfold T at hn
    exact hn (by rw [coeff_trim, if_neg no])
  have hn' : coeff d Q ≠ 0 := by
    unfold T at hn
    rwa [coeff_trim, if_pos hl] at hn
  refine ⟨d, ?_, hl, hn', ?_⟩
  · exact (degree_degLexDegree (f := T)).trans hdeg
  · exact product_bound Q ht hdeg.ge S hs

/-- Lower bound on the product of numbers in `1..k+1` whose excesses over 1
sum to `N`. -/
def gridMin (k N : ℕ) := (k + 1) ^ (N / k) * (N % k + 1)

private lemma combine_remainders (k t r : ℕ) (ht : t ≤ k) (hr : r < k)
    (h : k ≤ t + r) : (k + 1) * (t + r - k + 1) ≤ (t + 1) * (r + 1) := by
  let u := t + r - k
  let z := k - t
  have hu : u ≤ t := by dsimp [u]; omega
  have a : k + 1 = (t + 1) + z := by dsimp [z]; omega
  have b : r + 1 = (u + 1) + z := by dsimp [u,z]; omega
  calc
    _ = (t + 1) * (u + 1) + (u + 1) * z := by
      rw [a, add_mul, mul_comm z]
    _ ≤ (t + 1) * (u + 1) + (t + 1) * z :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)) _
    _ = _ := by rw [b, ← mul_add]

private lemma product_minimum_aux {J : Type} (s : Finset J) (k : ℕ)
    (hk : 0 < k) (v : J → ℕ) (hv : ∀ j, v j ≤ k) :
    ∃ a r : ℕ, r < k ∧ ∑ j ∈ s, v j = a * k + r ∧
      (k + 1) ^ a * (r + 1) ≤ ∏ j ∈ s, (v j + 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,hk,by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a,r,hr,he,hp⟩ := ih
    rw [sum_insert hj, he, prod_insert hj, mul_comm (v j + 1)]
    by_cases h : v j + r < k
    · refine ⟨a, v j + r, h, by omega, ?_⟩
      have hl : v j + r + 1 ≤ (r + 1) * (v j + 1) := by
        rw [mul_add, mul_one, add_mul, one_mul]
        omega
      exact (Nat.mul_le_mul_left _ hl).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hp)
    · have h' := hv j
      refine ⟨a+1, v j + r - k, by omega, by rw [add_mul, one_mul]; omega, ?_⟩
      rw [pow_succ, mul_assoc]
      have hl := combine_remainders k (v j) r h' hr (le_of_not_gt h)
      rw [mul_comm (v j + 1)] at hl
      exact (Nat.mul_le_mul_left _ hl).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hp)

private lemma product_minimum {J : Type} (s : Finset J) (k : ℕ)
    (v : J → ℕ) (hv : ∀ j, v j ≤ k) :
    gridMin k (∑ j ∈ s, v j) ≤ ∏ j ∈ s, (v j + 1) := by
  by_cases hk : k = 0
  · subst k
    have hz : ∀ j, v j = 0 := fun j => Nat.eq_zero_of_le_zero (hv j)
    simp [hz, gridMin]
  obtain ⟨a,r,hr,he,hp⟩ := product_minimum_aux s k (Nat.pos_of_ne_zero hk) v hv
  rw [gridMin, he, mul_comm a k, Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt hr, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact hp

omit [Fintype K] in
private lemma exponent_pos (R : MvPolynomial J K) (d : J →₀ ℕ)
    (hd : coeff d ((∏ j, X j) * R) ≠ 0) (j : J) : 0 < d j := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ j), mul_assoc, coeff_X_mul'] at hd
  by_contra! h
  simp [Finsupp.mem_support_iff, Nat.eq_zero_of_le_zero h] at hd

/-- The sharp integer product estimate after reserving one copy of
every variable. Each of the `m` remaining factors costs one degree. -/
def gridLower (q n m : ℕ) := gridMin (q - 2) ((q - 2) * n - m)

private lemma gridLower_le {m : ℕ} (d : J →₀ ℕ) (hv : ∀ j, 0 < d j)
    (hl : ∀ j, d j < Fintype.card K) (hd : d.degree = Fintype.card J + m) :
    gridLower (Fintype.card K) (Fintype.card J) m ≤
      ∏ j, (Fintype.card K - d j) := by
  let q := Fintype.card K
  let v := fun j => q - 1 - d j
  have hq : 1 < q := Fintype.one_lt_card
  have hdeg : ∑ j, d j = Fintype.card J + m :=
    (Finsupp.degree_eq_sum d).symm.trans hd
  have hsum : ∑ j, v j = (q - 2) * Fintype.card J - m := by
    unfold v
    rw [Finset.sum_tsub_distrib _ (fun j _ => Nat.le_sub_one_of_lt (hl j)), hdeg,
      sum_const, card_univ, smul_eq_mul, mul_comm]
    rw [show q - 1 = q - 2 + 1 by omega, add_mul, one_mul]
    omega
  have hv' (j : J) : v j ≤ q - 2 := by
    have := hv j
    unfold v
    omega
  have heq (j : J) : q - d j = v j + 1 := by
    have : d j < q := hl j
    unfold v
    omega
  have hp := product_minimum univ (q-2) v hv'
  rw [hsum] at hp
  simpa only [gridLower, ← heq] using hp

variable [Fintype I]

/-- A nonzero multiplier of degree `d` costs `d` additional rows. Here `S`
can be exactly the allowed points where the multiplier `Q` does not vanish. -/
theorem count_weighted (A : I → J → K) (a : J → K) (b : I → K)
    {P Q : MvPolynomial J K} {d : ℕ} (top : TopPart P Q d)
    (h : ¬ Killed (Fintype.card K) (((∏ j, X j) * ∏ i, lin (A i)) * P))
    (S : Set (J → K)) [Fintype S]
    (hs : ∀ x ∈ allowed A a b, eval x Q ≠ 0 → x ∈ S) :
    gridLower (Fintype.card K) (Fintype.card J) (Fintype.card I + d) ≤ Fintype.card S := by
  have ht := (shifted_top A a b).mul top
  obtain ⟨e,he,hq,hd,hdeg⟩ := ht.survives h
  have hs' (x : J → K) (hx : eval x (shifted A a b * Q) ≠ 0) : x ∈ S := by
    rw [map_mul, mul_ne_zero_iff, eval_shifted] at hx
    exact hs x hx.1 hx.2
  obtain ⟨t,htd,hl,hn,hcard⟩ := support_bound _ e he hq hd S hs'
  have htd' := htd.trans (hd.trans hdeg)
  rw [ht.eq _ htd', mul_assoc] at hn
  rw [add_assoc] at htd'
  exact (gridLower_le t (exponent_pos _ t hn) hl htd').trans hcard

/-- Rectangular count over an arbitrary finite field. -/
theorem count_field [DecidableEq J] (A : I → J → K)
    (h : ¬ Killed (Fintype.card K) ((∏ j, X j) * ∏ i, lin (A i)))
    (a : J → K) (b : I → K) :
    gridLower (Fintype.card K) (Fintype.card J) (Fintype.card I) ≤
      Fintype.card (allowed A a b) := by
  have h1 : TopPart (1 : MvPolynomial J K) 1 0 :=
    ⟨isHomogeneous_one _ _, le_of_eq totalDegree_one, fun _ _ => rfl⟩
  exact count_weighted A a b h1 (by rwa [mul_one]) _ (fun _ hx _ => hx)

/-- At five, the exact integer product bound is
`4 ^ (N / 3) * (N % 3 + 1)`, where `N = 3 * card J - card I`. -/
theorem count [DecidableEq J] (A : I → J → F)
    (h : ¬ Killed 5 ((∏ j, X j) * ∏ i, lin (A i)))
    (a : J → F) (b : I → F) :
    gridLower 5 (Fintype.card J) (Fintype.card I) ≤ Fintype.card (allowed A a b) := by
  simpa only [ZMod.card] using count_field A (by rwa [ZMod.card]) a b

/-- The additional affine exclusion still leaves exponentially many witnesses. -/
theorem count_extra [DecidableEq J] (A : I → J → F) (v : J → F)
    (h : ¬ Killed 5 (((∏ j, X j) * ∏ i, lin (A i)) * lin v))
    (a : J → F) (b : I → F) (c : F) :
    gridLower 5 (Fintype.card J) (Fintype.card I + 1) ≤
      Fintype.card {x : J → F // x ∈ allowed A a b ∧ ∑ j, v j * x j ≠ c} := by
  have hl : (lin v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  let S := {x : J → F | x ∈ allowed A a b ∧ ∑ j, v j * x j ≠ c}
  have hs (x : J → F) (hx : x ∈ allowed A a b)
      (hn : eval x (lin v - C c) ≠ 0) : x ∈ S :=
    ⟨hx,by simpa only [lin, map_sub, map_sum, map_mul, eval_C, eval_X, sub_ne_zero] using hn⟩
  have hc := count_weighted A a b (TopPart.shift hl c) (by rwa [ZMod.card]) S hs
  rw [ZMod.card] at hc
  exact hc.trans_eq (Fintype.card_congr (Equiv.refl S))

private lemma cube_bound (N : ℕ) : 4 ^ N ≤ (gridMin 3 N) ^ 3 := by
  have hr : 4 ^ (N % 3) ≤ (N % 3 + 1) ^ 3 := by
    have hw : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
    rcases hw with hw | hw | hw <;> rw [hw] <;> decide
  have hd : N = (N / 3) * 3 + N % 3 := by omega
  unfold gridMin
  rw [mul_pow, ← Nat.pow_mul]
  calc
    _ = 4 ^ ((N / 3) * 3) * 4 ^ (N % 3) := by rw [← pow_add, ← hd]
    _ ≤ _ := Nat.mul_le_mul_left _ hr

omit [Fintype I] in
/-- The square case gives `|U|³ ≥ 16^n` and in particular `|U|² ≥ 5^n`. -/
theorem square_card [DecidableEq J] (A : J → J → F)
    (h : ¬ Killed 5 ((∏ j, X j) * ∏ i, lin (A i)))
    (a b : J → F) :
    16 ^ Fintype.card J ≤ (Fintype.card (allowed A a b)) ^ 3 ∧
    5 ^ Fintype.card J ≤ (Fintype.card (allowed A a b)) ^ 2 := by
  let n := Fintype.card J
  let u := Fintype.card (allowed A a b)
  have hl : gridMin 3 (2 * n) ≤ u := by
    have h' := count A h a b
    change gridMin 3 (3 * n - n) ≤ u at h'
    rwa [show 3 * n - n = 2 * n by omega] at h'
  have hc : 16 ^ n ≤ u ^ 3 := by
    rw [show 16 = (4 : ℕ) ^ 2 by decide, ← Nat.pow_mul]
    exact (cube_bound _).trans (Nat.pow_le_pow_left hl _)
  refine ⟨hc, (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp ?_⟩
  calc
    (5 ^ n) ^ 3 = (5 ^ 3) ^ n := by rw [← Nat.pow_mul, mul_comm n, Nat.pow_mul]
    _ ≤ (16 ^ 2) ^ n := Nat.pow_le_pow_left (by decide) _
    _ = (16 ^ n) ^ 2 := by rw [← Nat.pow_mul, mul_comm 2, Nat.pow_mul]
    _ ≤ (u ^ 3) ^ 2 := Nat.pow_le_pow_left hc _
    _ = (u ^ 2) ^ 3 := by rw [← Nat.pow_mul, mul_comm 3, Nat.pow_mul]

/-- Every polynomial of total degree at most one has the coefficient
representation used by `affineEval`. -/
private lemma linear_repr (P : MvPolynomial J F) (h : P.totalDegree ≤ 1) :
    ∃ c : F, ∃ v : J → F, P = C c + lin v := by
  let v (j : J) := coeff (Finsupp.single j 1) P
  refine ⟨coeff 0 P, v, ?_⟩
  have hl : (lin v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  ext e
  by_cases he : 1 < e.degree
  · rw [coeff_eq_zero_of_totalDegree_lt (h.trans_lt he), coeff_add,
      hl.coeff_eq_zero he.ne', add_zero]
    exact (coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt (by simp) he)).symm
  by_cases hz : e = 0
  · subst e
    rw [coeff_add, coeff_zero_C, hl.coeff_eq_zero (by simp), add_zero]
  have hx : ∃ j, e j ≠ 0 := by
    by_contra! h0
    exact hz (Finsupp.ext h0)
  obtain ⟨j,hj⟩ := hx
  have hle : Finsupp.single j 1 ≤ e := Finsupp.single_le_iff.mpr (by omega)
  have hd := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single] at hd
  have heq : e = Finsupp.single j 1 := by
    have ht := (Finsupp.degree_eq_zero_iff (e - Finsupp.single j 1)).mp (by omega)
    exact (tsub_add_cancel_of_le hle).symm.trans (by rw [ht, zero_add])
  rw [coeff_add, coeff_C, if_neg (Ne.symm hz), zero_add, heq, lin, coeff_sum]
  rw [Finset.sum_eq_single j]
  · simp only [coeff_C_mul, coeff_X, if_true, mul_one, v]
  · intro i _ hn
    have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
      intro eq
      have := DFunLike.congr_fun eq i
      simp [hn] at this
    rw [coeff_C_mul, coeff_X, if_neg hne, mul_zero]
  · simp

/-- Literal polynomial restriction in degree at most one is injective. -/
theorem polynomial_injective [Nonempty J] (A : I → J → F) (h : survives_extra A)
    (a : J → F) (b : I → F) (P Q : MvPolynomial J F)
    (hp : P.totalDegree ≤ 1) (hq : Q.totalDegree ≤ 1)
    (he : ∀ x ∈ allowed A a b, eval x P = eval x Q) : P = Q := by
  obtain ⟨c,v,rfl⟩ := linear_repr P hp
  obtain ⟨d,w,rfl⟩ := linear_repr Q hq
  have eq : (c,v) = (d,w) := by
    apply affine_injective A h a b
    funext x
    change c + ∑ j, v j * x.val j = d + ∑ j, w j * x.val j
    simpa only [map_add, eval_C, lin, map_sum, map_mul, eval_X] using he x.val x.property
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

/-- A nonzero coefficient for the square relation matrix certifies
both affine avoidance and the integer count. The selected length
need not be supplied separately. -/
theorem certified [DecidableEq J] (A : Matrix J J F)
    (s : Finset ((J ⊕ J) × Fin 3))
    (hs : coeff (fours J)
      (∏ j ∈ s, lin (fun i => copies (graph (fun r c => A r c)) i j)) ≠ 0)
    (a b : J → F) :
    (∃ x : J → F, (∀ j, x j ≠ a j) ∧ ∀ i, A.mulVec x i ≠ b i) ∧
    gridLower 5 (Fintype.card J) (Fintype.card J) ≤
      Fintype.card ({x : J → F | (∀ j, x j ≠ a j) ∧ ∀ i, A.mulVec x i ≠ b i} : Set (J → F)) := by
  let B : J → J → F := fun i j => A i j
  have h : ¬ Killed 5 ((∏ j, X j) * ∏ i, lin (B i)) := graded B s hs
  let S := {x : J → F | (∀ j, x j ≠ a j) ∧ ∀ i, A.mulVec x i ≠ b i}
  have h1 : TopPart (1 : MvPolynomial J F) 1 0 :=
    ⟨isHomogeneous_one _ _, le_of_eq totalDegree_one, fun _ _ => rfl⟩
  have hc := count_weighted B a b h1 (by rwa [ZMod.card, mul_one]) S (fun _ hx _ => hx)
  rw [ZMod.card] at hc
  exact ⟨avoid B h a b, hc⟩

end Count

#print axioms avoid_field
#print axioms avoid
#print axioms avoid_extra
#print axioms affine_injective
#print axioms affine_span
#print axioms affine_card
#print axioms extra_of_certificates
#print axioms polynomial_injective
#print axioms support_bound
#print axioms count_weighted
#print axioms count_field
#print axioms count
#print axioms count_extra
#print axioms square_card
#print axioms certified

end AJT.GridTransfer
end
