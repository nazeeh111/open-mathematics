import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A rank bound from positive matrix weights

Here C is a real test function of mean zero. We only ask for the
translated cancellation identities. Tensor coordinates are functions,
so no tensor-product equivalences are needed.
-/
open Finset
noncomputable section
namespace AJT.Weights
variable {K I A D X : Type} [Field K] [Fintype K]
  [Fintype I] [Fintype A] [Fintype D] [Nonempty A]
  [AddCommGroup X] [Module K X] [Fintype X]

/-- The test functionals which are nonzero on some direction over a given
letter depend only on the linear span over that letter. -/
def Same (l : A → K) (u u' : A → D → ℝ) : Prop :=
  ∀ f : (D → ℝ) →ₗ[ℝ] ℝ, ∀ b, (∃ a, l a = b ∧ f (u a) ≠ 0) ↔
    (∃ a, l a = b ∧ f (u' a) ≠ 0)

/-- A system of letters with directions. The two families u and v certify that the
directions span. For each nonzero b we allow different positive weights. -/
structure Frame (K A D : Type) [Field K] [Fintype K] [Fintype A] [DecidableEq D] where
  C : K → ℝ
  mean : ∑ t, C t = 0
  unit : C 0 = 1
  letter : A → K
  u : A → D → ℝ
  v : A → D → ℝ
  dual : ∀ d e, ∑ a, v a d * u a e = if d = e then 1 else 0
  cancel : ∀ b : K, b ≠ 0 → ∃ w : A → ℝ, ∃ r : A → D → ℝ,
    (∀ a, 0 < w a) ∧ Same letter u r ∧ ∀ d e t, ∑ a, w a * r a d * r a e * C (letter a * b + t) = 0

lemma sum_zero_by_update [DecidableEq I] (i : I) (f : (I → A) → ℝ)
    (h : ∀ x, ∑ a, f (Function.update x i a) = 0) : ∑ x, f x = 0 := by
  let sw (z : (I → A) × A) := (Function.update z.1 i z.2, z.1 i)
  have twice : Function.Involutive sw := by
    rintro ⟨x,a⟩
    simp [sw]
  let e := Equiv.ofBijective sw twice.bijective
  have he := e.sum_comp (fun z => f z.1)
  simp only [Fintype.sum_prod_type] at he
  change (∑ x, ∑ a, f (Function.update x i a)) = ∑ x, ∑ _a : A, f x at he
  simp only [h, sum_const_zero, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [Fintype K] in
private lemma kill_one [DecidableEq I] (C : K → ℝ) (g : I → A → ℝ)
    (l : I → A → K) (i : I)
    (h : ∀ z, ∑ a, g i a * C (l i a + z) = 0) (t : K) :
    (∑ x : I → A, (∏ j, g j (x j)) * C ((∑ j, l j (x j)) + t)) = 0 := by
  apply sum_zero_by_update i
  intro x
  let L := ∑ j ∈ univ.erase i, l j (x j)
  let G := ∏ j ∈ univ.erase i, g j (x j)
  have hz := congrArg (fun u : ℝ => G * u) (h (L + t))
  dsimp only at hz
  rw [mul_zero, mul_sum] at hz
  rw [← hz]
  apply Fintype.sum_congr
  intro a
  have hl : (∑ j, l j (Function.update x i a j)) = l i a + L := by
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hg : (∏ j, g j (Function.update x i a j)) = G * g i a := by
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hl, hg, add_assoc, mul_assoc]

lemma ortho (C : K → ℝ) (mean : ∑ a, C a = 0)
    (L : X →ₗ[K] K) (hL : L ≠ 0) :
    (∑ x, C (L x)) = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, L y ≠ 0 := by
    by_contra! hn
    exact hL (LinearMap.ext hn)
  let z := (L y)⁻¹ • y
  have hz : L z = 1 := by simp [z,hy]
  have hc (x : X) : ∑ t : K, C (L (x + t • z)) = 0 := by
    simp only [map_add, map_smul, hz, smul_eq_mul, mul_one]
    exact (Equiv.sum_comp (Equiv.addLeft (L x)) C).trans mean
  have hh : (∑ t : K, ∑ x, C (L (x + t • z))) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero (fun x _ => hc x)
  have hfix (t : K) : ∑ x, C (L (x + t • z)) = ∑ x, C (L x) :=
    Equiv.sum_comp (Equiv.addRight (t • z)) (fun x => C (L x))
  simp only [hfix, sum_const, card_univ, nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

namespace Frame
variable [DecidableEq D] [DecidableEq I]
variable (B : Frame K A D)
def assemble (L : I → X →ₗ[K] K) (s : I → A) : X →ₗ[K] K :=
  ∑ i, B.letter (s i) • L i

def ev (s : I → A) (t : I → D) : ℝ := ∏ i, B.u (s i) (t i)

def dot (v : (I → D) → ℝ) (s : I → A) : ℝ :=
  ∑ t, v t * B.ev s t

omit [Nonempty A] in
lemma separated (v : (I → D) → ℝ) (hv : v ≠ 0) :
    ∃ s, B.dot v s ≠ 0 := by
  by_contra! h
  apply hv
  funext t
  have H (r : I → D) :
      ∑ s : I → A, (∏ i, B.v (s i) (t i)) * B.ev s r = if t = r then 1 else 0 := by
    simp only [ev, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => B.v a (t i) * B.u a (r i))]
    simp only [B.dual]
    split
    next ht =>
      subst r
      simp
    next ht =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  have hz : ∑ s : I → A, (∏ i, B.v (s i) (t i)) * B.dot v s = 0 := by simp [h]
  simp only [dot, mul_sum] at hz
  rw [sum_comm] at hz
  have hc (r : I → D) :
      (∑ s, (∏ i, B.v (s i) (t i)) * (v r * B.ev s r)) =
        if t = r then v r else 0 := by
    simp_rw [mul_left_comm _ (v r), ← mul_sum, H]
    split <;> simp
  simp only [hc, Fintype.sum_ite_eq] at hz
  exact hz


omit [Nonempty A] [Fintype D] [Fintype X] [DecidableEq I] in
lemma assemble_apply (L : I → X →ₗ[K] K) (s : I → A) (x : X) :
    B.assemble L s x = ∑ i, B.letter (s i) * L i x := by
  simp only [assemble, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

omit [Nonempty A] [Fintype D] in
private lemma ortho_at (L w : X →ₗ[K] K) [Decidable (L = w)] :
    (∑ x, B.C (L x - w x)) = if L = w then (Fintype.card X : ℝ) else 0 := by
  by_cases hl : L = w
  · subst w
    simp [B.unit]
  rw [if_neg hl]
  exact ortho B.C B.mean (L-w) (sub_ne_zero.mpr hl)

def detects (L : I → X →ₗ[K] K) (v : (I → D) → ℝ) (w : X →ₗ[K] K) : Prop :=
  ∃ s, B.assemble L s = w ∧ B.dot v s ≠ 0

def varied (u : I → A → D → ℝ) (v : (I → D) → ℝ) (s : I → A) : ℝ :=
  ∑ t, v t * ∏ i, u i (s i) (t i)

def seen (L : I → X →ₗ[K] K) (v : (I → D) → ℝ) (w : X →ₗ[K] K)
    (u : I → A → D → ℝ) : Prop := ∃ s, B.assemble L s = w ∧ varied u v s ≠ 0

omit [Nonempty A] [Fintype X] in
lemma seen_replace (L : I → X →ₗ[K] K) (v : (I → D) → ℝ) (w : X →ₗ[K] K)
    (u u' : I → A → D → ℝ) (i : I) (ag : ∀ j, j ≠ i → u j = u' j)
    (hs : Same B.letter (u i) (u' i)) :
    B.seen L v w u ↔ B.seen L v w u' := by
  classical
  let evalAt (s : I → A) : (D → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun r => ∑ t : I → D, (v t * ∏ j ∈ univ.erase i, u j (s j) (t j)) * r (t i)
      map_add' := by intro r q; simp [mul_add,sum_add_distrib]
      map_smul' := by
        intro x r
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
        apply Fintype.sum_congr
        intro t
        ring }
  have at_s (s : I → A) (a : A) (d : I → A → D → ℝ) (hd : ∀ j, j ≠ i → u j = d j) :
      varied d v (Function.update s i a) = evalAt s (d i a) := by
    apply Fintype.sum_congr
    intro t
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self, ← mul_assoc]
    congr 2
    apply prod_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    rw [Function.update_of_ne ne, hd j ne]
  have unchanged (s : I → A) (a : A) (ha : B.letter a = B.letter (s i)) :
      B.assemble L (Function.update s i a) = B.assemble L s := by
    apply sum_congr rfl
    intro j _
    by_cases e : j = i
    · subst j
      rw [Function.update_self,ha]
    rw [Function.update_of_ne e]
  have idu (j : I) (_ : j ≠ i) : u j = u j := rfl
  constructor
  · rintro ⟨s,eq,ne⟩
    have nv := at_s s (s i) u idu
    rw [Function.update_eq_self] at nv
    obtain ⟨a,ha,na⟩ := (hs (evalAt s) (B.letter (s i))).mp ⟨s i,rfl,nv ▸ ne⟩
    exact ⟨Function.update s i a,(unchanged s a ha).trans eq,
      fun e => na ((at_s s a u' ag).symm.trans e)⟩
  · rintro ⟨s,eq,ne⟩
    have nv := at_s s (s i) u' ag
    rw [Function.update_eq_self] at nv
    obtain ⟨a,ha,na⟩ := (hs (evalAt s) (B.letter (s i))).mpr ⟨s i,rfl,nv ▸ ne⟩
    exact ⟨Function.update s i a,(unchanged s a ha).trans eq,
      fun e => na ((at_s s a u idu).symm.trans e)⟩

omit [Nonempty A] [Fintype X] in
lemma seen_iff (L : I → X →ₗ[K] K) (v : (I → D) → ℝ) (w : X →ₗ[K] K)
    (u : I → A → D → ℝ) (hs : ∀ i, Same B.letter B.u (u i)) :
    B.detects L v w ↔ B.seen L v w u := by
  let d (S : Finset I) (j : I) := if j ∈ S then u j else B.u
  suffices aux : ∀ S : Finset I, B.detects L v w ↔ B.seen L v w (d S) by
    simpa only [d, mem_univ, if_true] using aux univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have no (i : I) : i ∉ (∅ : Finset I) := by simp
    simp only [d, no, if_false]
    rfl
  | @insert i S no ih =>
    rw [ih]
    apply seen_replace B L v w _ _ i
    · intro j h
      simp [d,h]
    · simpa [d,no] using hs i

def test (L : I → X →ₗ[K] K) (g : I → A → ℝ) (u : I → A → D → ℝ)
    (v : (I → D) → ℝ) (w : X →ₗ[K] K) (x : X) : ℝ :=
  ∑ s : I → A, ((∏ i, g i (s i)) * (varied u v s)^2) * B.C (B.assemble L s x - w x)

omit [Nonempty A] in
private lemma detects_iff (L : I → X →ₗ[K] K) (g : I → A → ℝ) (u : I → A → D → ℝ)
    (hg : ∀ i a, 0 < g i a) (v : (I → D) → ℝ) (w : X →ₗ[K] K) :
    B.seen L v w u ↔ 0 < ∑ x, B.test L g u v w x := by
  classical
  unfold test
  rw [sum_comm]
  simp_rw [← mul_sum, B.ortho_at]
  have pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp (s : I → A) : 0 < ∏ i, g i (s i) := by
    suffices aux : ∀ S : Finset I, 0 < ∏ i ∈ S, g i (s i) from aux univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      exact mul_pos (hg i _) ih
  constructor
  · rintro ⟨s,hs,hv⟩
    apply sum_pos'
    · intro t _
      exact mul_nonneg (mul_nonneg (hp t).le (sq_nonneg _))
        (by split <;> first | exact pos.le | exact le_rfl)
    · refine ⟨s, mem_univ _, ?_⟩
      rw [if_pos hs]
      exact mul_pos (mul_pos (hp s) (sq_pos_of_ne_zero hv)) pos
  · intro h
    refine Classical.byContradiction (fun no => ?_)
    apply (not_le_of_gt h)
    apply sum_nonpos
    intro s _
    split
    next eq =>
      have e : varied u v s = 0 := by
        exact Classical.byContradiction (fun ne => no ⟨s,eq,ne⟩)
      simp [e]
    next => simp

omit [Fintype X] in
private lemma test_zero (L : I → X →ₗ[K] K) (g : I → A → ℝ) (u : I → A → D → ℝ)
    (v : (I → D) → ℝ) (w : X →ₗ[K] K) (x : X) (i : I)
    (hi : ∀ d e t, ∑ a, g i a * u i a d * u i a e *
      B.C (B.letter a * L i x + t) = 0) :
    B.test L g u v w x = 0 := by
  let f (r t : I → D) (s : I → A) :=
    v r * v t * ((∏ j, g j (s j) * u j (s j) (r j) * u j (s j) (t j)) *
      B.C (B.assemble L s x - w x))
  have hz (r t : I → D) : ∑ s, f r t s = 0 := by
    unfold f
    rw [← mul_sum]
    simp only [assemble, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_add_neg]
    rw [kill_one B.C (fun j a => g j a * u j a (r j) * u j a (t j))
      (fun j a => B.letter a * L j x) i (hi (r i) (t i)), mul_zero]
  have he (s : I → A) : (∏ j, g j (s j)) * (varied u v s)^2 *
      B.C (B.assemble L s x - w x) = ∑ r, ∑ t, f r t s := by
    simp only [varied, pow_two, sum_mul_sum, mul_sum, sum_mul]
    apply Fintype.sum_congr
    intro r
    apply Fintype.sum_congr
    intro t
    simp only [f, prod_mul_distrib]
    ring
  unfold test
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [sum_comm]
  exact sum_eq_zero fun t _ => hz r t

/-- Transfer of nonzero evaluations between two fibres along a private normal. -/
lemma shift (L : I → X →ₗ[K] K) (bad : I → K)
    (cover : ∀ y, ∃ i, L i y = bad i) (j : I)
    (priv : ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i)
    (v : (I → D) → ℝ) (w : X →ₗ[K] K) (c : K) :
    B.detects L v (w + c • L j) ↔ B.detects L v w := by
  classical
  obtain ⟨y,hy,h⟩ := priv
  have hμ : ∀ i, ∃ u : A → ℝ, ∃ r : A → D → ℝ, (∀ a, 0 < u a) ∧ Same B.letter B.u r ∧
      (i ≠ j → ∀ d e t, ∑ a, u a * r a d * r a e *
        B.C (B.letter a * (L i y - bad i) + t) = 0) := by
    intro i
    by_cases hi : i = j
    · exact ⟨fun _ => 1, B.u, fun _ => zero_lt_one, fun _ _ => Iff.rfl, fun n => (n hi).elim⟩
    obtain ⟨u,r,hu,hk,hs⟩ := B.cancel (L i y - bad i) (sub_ne_zero.mpr (h i hi))
    exact ⟨u,r,hu,hk, fun _ => hs⟩
  choose g u hg hs hc using hμ
  rw [B.seen_iff L v _ u hs,B.seen_iff L v w u hs,
    B.detects_iff L g u hg, B.detects_iff L g u hg]
  have eq (x : X) : B.test L g u v (w + c • L j) x = B.test L g u v w x := by
    by_cases h0 : L j x = 0
    · simp [test, h0]
    obtain ⟨i,hi⟩ := cover (y - x)
    rw [map_sub] at hi
    have hn : i ≠ j := by
      intro ij
      subst i
      rw [hy] at hi
      exact h0 (sub_eq_self.mp hi)
    have h1 : L i x = L i y - bad i := by rw [← hi, sub_sub_cancel]
    have hz (t : X →ₗ[K] K) : B.test L g u v t x = 0 :=
      B.test_zero L g u v t x i (by rw [h1]; exact hc i hn)
    rw [hz,hz]
  rw [Fintype.sum_congr _ _ eq]

variable (L : I → X →ₗ[K] K) (bad : I → K)
  (cover : ∀ y, ∃ i, L i y = bad i)
  (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i)

include cover priv in
lemma all_detect (v : (I → D) → ℝ) (hv : v ≠ 0) (c : I → K) :
    B.detects L v (∑ i, c i • L i) := by
  have move (g : I → K) (S : Finset I) :
      B.detects L v (∑ i ∈ S, g i • L i) ↔ B.detects L v 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj, add_comm, B.shift L bad cover j (priv j), ih]
  obtain ⟨s,hs⟩ := B.separated v hv
  rw [move, ← move (fun i => B.letter (s i)) univ]
  exact ⟨s, rfl, hs⟩

include B cover priv in
/-- Counting the evaluation rank over the combinations of an independent sublist.
This version keeps every label, giving the exponent m instead of m - 2. -/
theorem count {J : Type} [Fintype J] (e : J → I)
    (separate : ∀ j : J, ∃ y : X, ∀ i : I, L i y = (if i = e j then 1 else 0) ∨
      (∀ k, i ≠ e k))
    (he : Function.Injective e) :
    Fintype.card K ^ Fintype.card J * Fintype.card D ^ Fintype.card I ≤
      Fintype.card A ^ Fintype.card I := by
  classical
  let c (f : J → K) (i : I) : K := ∑ j, if e j = i then f j else 0
  let W (f : J → K) : X →ₗ[K] K := ∑ i, c f i • L i
  have hi : Function.Injective W := by
    intro f g efg
    funext j
    obtain ⟨y,hy⟩ := separate j
    have hw (u : J → K) : W u y = u j := by
      simp only [W, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [sum_eq_single (e j)]
      · have h : L (e j) y = 1 := by
          rcases hy (e j) with h|h
          · simpa using h
          · exact False.elim (h j rfl)
        simp [h,c,he.eq_iff]
      · intro b _ hb
        rcases hy b with h|h
        · simp [h,hb]
        · have hc : c u b = 0 := sum_eq_zero (fun i _ => if_neg (Ne.symm (h i)))
          rw [hc,zero_mul]
      · simp
    exact (hw f).symm.trans ((congrArg (fun a : X →ₗ[K] K => a y) efg).trans (hw g))
  let P (r : (J → K) → (I → D) → ℝ) (s : I → A) :=
    ∑ f : J → K, if B.assemble L s = W f then B.dot (r f) s else 0
  let Q : ((J → K) → (I → D) → ℝ) →ₗ[ℝ] ((I → A) → ℝ) :=
    { toFun := P
      map_add' := by
        intro r t
        ext s
        simp only [P, Pi.add_apply, dot, add_mul, sum_add_distrib]
        rw [← sum_add_distrib]
        apply Fintype.sum_congr
        intro f
        split <;> simp
      map_smul' := by
        intro u r
        ext s
        simp only [P, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, dot, mul_sum,
          mul_ite, mul_zero, mul_assoc] }
  have inj : Function.Injective Q := by
    intro r t h
    funext f
    refine sub_eq_zero.mp ?_
    refine Classical.byContradiction (fun hv => ?_)
    obtain ⟨s,hs,ne⟩ := B.all_detect L bad cover priv (r f - t f) hv (c f)
    change B.assemble L s = W f at hs
    have ht := congrFun h s
    change P r s = P t s at ht
    simp only [P, hs, hi.eq_iff, Fintype.sum_ite_eq] at ht
    apply ne
    simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr ht
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at dim
  simpa only [Module.finrank_pi, Fintype.card_fun, sum_const, card_univ, smul_eq_mul] using dim

include B cover priv in
/-- The rank count excludes an irredundant cover by two independent lists. -/
theorem two_lists (small : Fintype.card A ^ 2 < Fintype.card K * Fintype.card D ^ 2)
    (side : I → Prop) [DecidablePred side]
    (split : ∀ j, ∃ y : X, ∀ i, (side i ↔ side j) → L i y = if i = j then 1 else 0) :
    False := by
  classical
  have l0 := B.count L bad cover priv (fun j : {i // side i} => j.val)
    (by
      intro j
      obtain ⟨y,hy⟩ := split j.val
      refine ⟨y, ?_⟩
      intro i
      by_cases h : side i
      · exact Or.inl (hy i (iff_of_true h j.property))
      · exact Or.inr (fun k eq => h (eq.symm ▸ k.property)))
    Subtype.val_injective
  have l1 := B.count L bad cover priv (fun j : {i // ¬side i} => j.val)
    (by
      intro j
      obtain ⟨y,hy⟩ := split j.val
      refine ⟨y, ?_⟩
      intro i
      by_cases h : side i
      · exact Or.inr (fun k eq => k.property ((congrArg side (show i = k.val from eq)).mp h))
      · exact Or.inl (hy i (iff_of_false h j.property)))
    Subtype.val_injective
  have both := Nat.mul_le_mul l0 l1
  have total : Fintype.card {i // side i} + Fintype.card {i // ¬side i} = Fintype.card I := by
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  rw [mul_mul_mul_comm, ← pow_add, total, ← pow_two, ← pow_two,
      ← pow_mul, ← pow_mul, Nat.mul_comm (Fintype.card I) 2, pow_mul, pow_mul, ← mul_pow] at both
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨(cover 0).choose⟩
  exact (not_le_of_gt (Nat.pow_lt_pow_left small hpos.ne')) both


include B in
theorem avoid (small : Fintype.card A ^ 2 < Fintype.card K * Fintype.card D ^ 2)
    (side : I → Prop) [DecidablePred side]
    (split : ∀ j, ∃ y : X, ∀ i, (side i ↔ side j) → L i y = if i = j then 1 else 0) :
    ∃ x : X, ∀ i, L i x ≠ bad i := by
  classical
  by_contra! no
  let C (s : Finset I) : Prop := ∀ x, ∃ i ∈ s, L i x = bad i
  let P := (univ : Finset (Finset I)).filter C
  have hc : (univ : Finset I) ∈ P := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x
    obtain ⟨i,hi⟩ := no x
    exact ⟨i,mem_univ _,hi⟩
  obtain ⟨s,hs,least⟩ := exists_min_image P Finset.card ⟨_,hc⟩
  have hcover : C s := (mem_filter.mp hs).2
  let L' (i : s) := L i.val
  let b' (i : s) := bad i.val
  have cov : ∀ x, ∃ i : s, L' i x = b' i := by
    intro x
    obtain ⟨i,hi,eq⟩ := hcover x
    exact ⟨⟨i,hi⟩,eq⟩
  have pr : ∀ j : s, ∃ y, L' j y = b' j ∧ ∀ i : s, i ≠ j → L' i y ≠ b' i := by
    intro j
    have h : ¬ C (s.erase j.val) := by
      intro cc
      exact (not_le_of_gt (card_erase_lt_of_mem j.property))
        (least _ (mem_filter.mpr ⟨mem_univ _,cc⟩))
    unfold C at h
    push_neg at h
    obtain ⟨y,hy⟩ := h
    have on (i : s) (ne : i ≠ j) : L' i y ≠ b' i :=
      hy i.val (mem_erase.mpr ⟨fun eq => ne (Subtype.ext eq),i.property⟩)
    obtain ⟨u,hu⟩ := cov y
    have uj : u = j := by
      by_contra hne
      exact on u hne hu
    exact ⟨y,uj ▸ hu,on⟩
  apply B.two_lists L' b' cov pr small (fun j : s => side j.val)
  intro j
  obtain ⟨y,hy⟩ := split j.val
  refine ⟨y, ?_⟩
  intro i hi
  change L i.val y = _
  rw [hy i.val hi]
  simp only [Subtype.val_inj]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def row (M : Matrix ι ι K) (i : ι) : (ι → K) →ₗ[K] K where
  toFun x := M.mulVec x i
  map_add' u v := by simp [Matrix.mulVec_add]
  map_smul' r v := by simp [Matrix.mulVec_smul, smul_eq_mul]

include B in
theorem matrix_surjective (small : Fintype.card A ^ 2 < Fintype.card K * Fintype.card D ^ 2)
    (M : Matrix ι ι K) (hm : Function.Surjective M.mulVec) (a b : ι → K) :
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  classical
  let L : ι ⊕ ι → ((ι → K) →ₗ[K] K) := Sum.elim (fun i => LinearMap.proj i) (row M)
  let bad := Sum.elim a b
  let side : ι ⊕ ι → Prop := Sum.elim (fun _ => True) (fun _ => False)
  have split : ∀ j, ∃ y, ∀ i, (side i ↔ side j) → L i y = if i = j then 1 else 0 := by
    rintro (j|j)
    · refine ⟨Pi.single j 1, ?_⟩
      rintro (i|i) h
      · change (Pi.single j 1 : ι → K) i = _
        simp [Pi.single_apply]
      · simp [side] at h
    · obtain ⟨y,hy⟩ := hm (Pi.single j 1)
      refine ⟨y, ?_⟩
      rintro (i|i) h
      · simp [side] at h
      · change M.mulVec y i = _
        simp [hy, Pi.single_apply]
  obtain ⟨x,hx⟩ := B.avoid L bad small side split
  exact ⟨x,fun i => hx (.inl i), fun i => hx (.inr i)⟩

include B in
/-- Every frame satisfying the cardinality bound yields affine avoidance,
with no bound on the number of rows. -/
theorem matrix (small : Fintype.card A ^ 2 < Fintype.card K * Fintype.card D ^ 2)
    (M : Matrix ι ι K) (hm : IsUnit M) (a b : ι → K) :
    ∃ x : ι → K, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  apply B.matrix_surjective small M
  obtain ⟨N,hN⟩ := hm
  subst M
  intro y
  refine ⟨Matrix.mulVec (↑(N⁻¹) : Matrix ι ι K) y, ?_⟩
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

include B in
/-- With one forbidden value zero in every coordinate this is the original matrix conclusion. -/
theorem nowhere_zero (small : Fintype.card A ^ 2 < Fintype.card K * Fintype.card D ^ 2)
    (M : Matrix ι ι K) (hm : IsUnit M) :
    ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0) :=
  B.matrix small M hm 0 0

#print axioms count
#print axioms two_lists
#print axioms avoid
#print axioms matrix
#print axioms nowhere_zero
end Frame
end AJT.Weights
