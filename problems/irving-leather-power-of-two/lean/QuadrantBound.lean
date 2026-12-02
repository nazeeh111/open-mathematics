import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite algebra for the balanced four-quadrant cut at order eight. -/

namespace IrvingLeather.QuadrantBound

open scoped BigOperators

/-- The local inputs supplied by the size-four classification. The four
triple counts are indexed by the single omitted agent. -/
structure Local where
  full : ℕ
  triple : Fin 4 → ℕ

def Local.classified (q : Local) : Prop :=
  (q.full ≤ 8 ∧ ∀ i, q.triple i ≤ 3) ∨ (q.full = 10 ∧ ∀ i, q.triple i = 2)

def Local.score (q : Local) : ℕ := q.full ^ 2 + ∑ d, q.triple d ^ 2

private theorem triple_bound (q : Local) (h : ∀ i, q.triple i ≤ 3) :
    (∑ d, q.triple d ^ 2) ≤ 36 := by
  calc
    _ ≤ ∑ _ : Fin 4, 3 ^ 2 := Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) 2
    _ = 36 := by decide

private theorem smallScore (q : Local) (hc : q.classified) (small : q.full < 10) :
    q.score ≤ 100 := by
  rcases hc with ⟨hu, ht⟩ | ⟨hu, _⟩
  · have h := Nat.pow_le_pow_left hu 2
    have g := triple_bound q ht
    unfold Local.score
    omega
  · omega

private theorem scoreBound (q : Local) (hc : q.classified) : q.score ≤ 116 := by
  rcases hc with ⟨hu, ht⟩ | ⟨hu, ht⟩
  · have h := Nat.pow_le_pow_left hu 2
    have g := triple_bound q ht
    unfold Local.score
    omega
  · simp [Local.score, hu, ht]

/-- Either triple stage has independent injective indices in its two
nontrivial quadrants. Its two singleton factors equal one. -/
structure TripleStage (ι : Type*) where
  left : ι ↪ Fin 4
  right : ι ↪ Fin 4

def TripleStage.count {ι : Type*} [Fintype ι] (t : TripleStage ι) (p q : Local) : ℕ :=
  ∑ i, p.triple (t.left i) * q.triple (t.right i)

private theorem injectSum {ι : Type*} [Fintype ι] (e : ι ↪ Fin 4) (h : Fin 4 → ℕ) :
    (∑ i, h (e i)) ≤ ∑ d, h d := by
  classical
  rw [← Finset.sum_image e.injective.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private theorem tripleStageBound {ι : Type*} [Fintype ι] (t : TripleStage ι) (p q : Local) :
    2 * t.count p q ≤ (∑ d, p.triple d ^ 2) + ∑ d, q.triple d ^ 2 := by
  unfold TripleStage.count
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, ((p.triple (t.left i)) ^ 2 + (q.triple (t.right i)) ^ 2) :=
      Finset.sum_le_sum fun i _ => by
        simpa [mul_assoc] using two_mul_le_add_sq (p.triple (t.left i)) (q.triple (t.right i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (injectSum t.left (fun d => p.triple d ^ 2))
        (injectSum t.right (fun d => q.triple d ^ 2))

/-- A size-two quadrant has at most two doubled entries in the compatible
cycles. The exceptional set may be larger than the actual set of doubles. -/
def AtMostTwoDoubled {ι : Type*} (w : ι → ℕ) : Prop :=
  ∃ d : Finset ι, d.card ≤ 2 ∧ (∀ i ∈ d, w i ≤ 2) ∧ ∀ i ∉ d, w i ≤ 1

private theorem fourthMoment {ι : Type*} [Fintype ι] (six : Fintype.card ι ≤ 6)
    (w : ι → ℕ) (hw : AtMostTwoDoubled w) : (∑ i, w i ^ 4) ≤ 36 := by
  classical
  obtain ⟨d, hd, inside, outside⟩ := hw
  have term (i : ι) : w i ^ 4 ≤ 1 + (if i ∈ d then 15 else 0) := by
    by_cases hi : i ∈ d
    · simpa [hi] using Nat.pow_le_pow_left (inside i hi) 4
    · simpa [hi] using Nat.pow_le_pow_left (outside i hi) 4
  calc
    _ ≤ ∑ i, (1 + if i ∈ d then 15 else 0) := Finset.sum_le_sum fun i _ => term i
    _ = Fintype.card ι + d.card * 15 := by
      simp [Finset.sum_add_distrib, ← Finset.sum_filter]
    _ ≤ 36 := by omega

private theorem productAMGM (a b c d : ℕ) :
    4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith only [two_mul_le_add_sq (a*b) (c*d), two_mul_le_add_sq (a^2) (b^2),
    two_mul_le_add_sq (c^2) (d^2)]

structure MiddleStage (ι : Type*) where
  a : ι → ℕ
  b : ι → ℕ
  c : ι → ℕ
  d : ι → ℕ

def MiddleStage.count {ι : Type*} [Fintype ι] (m : MiddleStage ι) : ℕ :=
  ∑ i, m.a i * m.b i * m.c i * m.d i

def MiddleStage.valid {ι : Type*} [Fintype ι] (m : MiddleStage ι) : Prop :=
  Fintype.card ι ≤ 6 ∧ AtMostTwoDoubled m.a ∧ AtMostTwoDoubled m.b ∧
    AtMostTwoDoubled m.c ∧ AtMostTwoDoubled m.d

theorem middleBound {ι : Type*} [Fintype ι] (m : MiddleStage ι) (hm : m.valid) :
    m.count ≤ 36 := by
  obtain ⟨six, ha, hb, hc, hd⟩ := hm
  have four : 4 * m.count ≤
      (∑ i, m.a i^4) + (∑ i, m.b i^4) + (∑ i, m.c i^4) + ∑ i, m.d i^4 := by
    unfold MiddleStage.count
    rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => productAMGM _ _ _ _
  have h₁ := fourthMoment six _ ha
  have h₂ := fourthMoment six _ hb
  have h₃ := fourthMoment six _ hc
  have h₄ := fourthMoment six _ hd
  omega

section Total

variable {J K I : Type*} [Fintype J] [Fintype K] [Fintype I]

/-- The products at sizes zero and four, two products of triple counts
at sizes one and three, and the four-factor middle contribution. -/
def total (a b c d : Local) (odd₁ : TripleStage J) (odd₃ : TripleStage K) (m : MiddleStage I) :=
  a.full * c.full + odd₁.count a c + m.count + odd₃.count b d + b.full * d.full

theorem aggregate (a b c d : Local) (odd₁ : TripleStage J) (odd₃ : TripleStage K)
    (m : MiddleStage I) (hm : m.valid) :
    2 * total a b c d odd₁ odd₃ m ≤ 72 + a.score + b.score + c.score + d.score := by
  have e₀ := two_mul_le_add_sq a.full c.full
  have e₄ := two_mul_le_add_sq b.full d.full
  have e₁ := tripleStageBound odd₁ a c
  have e₃ := tripleStageBound odd₃ b d
  have e₂ := middleBound m hm
  unfold total Local.score
  linarith

theorem bound268 (a b c d : Local) (odd₁ : TripleStage J) (odd₃ : TripleStage K)
    (m : MiddleStage I) (hm : m.valid)
    (ha : a.classified) (hb : b.classified) (hc : c.classified) (hd : d.classified) :
    total a b c d odd₁ odd₃ m ≤ 268 := by
  have h := aggregate a b c d odd₁ odd₃ m hm
  have h₁ := scoreBound a ha
  have h₂ := scoreBound b hb
  have h₃ := scoreBound c hc
  have h₄ := scoreBound d hd
  omega

theorem bound260 (a b c d : Local) (odd₁ : TripleStage J) (odd₃ : TripleStage K)
    (m : MiddleStage I) (hm : m.valid)
    (ha : a.classified) (hb : b.classified) (hc : c.classified) (hd : d.classified)
    (small : a.full < 10 ∨ b.full < 10 ∨ c.full < 10 ∨ d.full < 10) :
    total a b c d odd₁ odd₃ m ≤ 260 := by
  have h := aggregate a b c d odd₁ odd₃ m hm
  have h₁ := scoreBound a ha
  have h₂ := scoreBound b hb
  have h₃ := scoreBound c hc
  have h₄ := scoreBound d hd
  rcases small with s | s | s | s
  · have := smallScore a ha s
    omega
  · have := smallScore b hb s
    omega
  · have := smallScore c hc s
    omega
  · have := smallScore d hd s
    omega

end Total

#print axioms middleBound
#print axioms aggregate
#print axioms bound268
#print axioms bound260
end IrvingLeather.QuadrantBound
