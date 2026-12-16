import Direct.LearnAccess

/-! Reading of the input and output conventions without a formula
or a hidden coefficient vector as an argument of the learner.
Every oracle step in a Program asks one full Boolean query. -/

open Finset UniformBarrier
open Direct.Oracle
open scoped Classical
namespace CheckLearner

abbrev Seeds (n d : ℕ) :=
  let a := Fintype.card (Fin n)
  Fin (2^d * (2*a + a*d + 2)) → Input (Fin n)

theorem fair_bits (n d : ℕ) :
    Fintype.card (Seeds n d) = 2^(n * (2^d * (2*n + n*d + 2))) := by
  simp only [Seeds,Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_mul]

def Checks (n w : ℕ) : Prop :=
  ∃ Q : Seeds n w → Program (Fin n) (UniformBarrier.Tree (Fin n)),
    (∀ z, (Q z).cost ≤
      (2^w * (n * ((2^w * (2*n+n*w+2))*2)) + 1) * 2^((w+1)*w)) ∧
    (∀ z f, height ((Q z).run f) ≤ w*w ∧ ((Q z).run f).leaves ≤ 2^(w*w)) ∧
    ∀ (f : Input (Fin n) → Bool) (m : ℕ)
      (S : Fin m → Finset (Fin n)) (y : Fin m → Input (Fin n)),
      (∀ a, (S a).card ≤ w) →
      (∀ (x : Input (Fin n)) a b, (∀ i ∈ S a, x i = y a i) → (∀ i ∈ S b, x i = y b i) → a = b) →
      (∀ x, f x = true ↔ ∃ a, ∀ i ∈ S a, x i = y a i) →
      3 * Fintype.card (Seeds n w) ≤
        4 * (univ.filter fun z : Seeds n w => ∀ x, ((Q z).run f).run x = f x).card

theorem accepted (n w : ℕ) : Checks n w := by
  obtain ⟨Q,cost,size,ok⟩ := hidden_formula (Fin n) w
  refine ⟨Q,?_,size,?_⟩
  · simpa only [budget,probe,trials,rounds,Fintype.card_fin] using cost
  intro f m S y width incompatible computes
  exact ok f (Fin m) S y ⟨width,incompatible,computes⟩

#print axioms accepted
#print axioms Direct.Oracle.hidden_formula
#print axioms Direct.Oracle.exact_oracle
#print axioms Direct.Oracle.learn_reads
#print axioms Direct.Oracle.grow_spec
#print axioms Direct.Oracle.reliable
#print axioms Direct.Oracle.drop

end CheckLearner
