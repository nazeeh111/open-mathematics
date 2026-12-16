import Direct.Universal

/-! A single table of full Boolean strings and a fixed decoder. The
indices and responses precede the term count, target, and all terms.
The decoder may use arbitrary computation. -/
open UniformBarrier Direct.Oracle Finset
open scoped Classical

namespace CheckExact

def size (n w : ℕ) := 2^w*(2*((1+(Nat.log 2 (2*n+1)+1)*w)*2^w)+1)

def Task (n w : ℕ) : Prop :=
  ∃ (z : Fin (size n w) → Input (Fin n))
    (out : (Fin (size n w) → Bool) → UniformBarrier.Tree (Fin n)),
    (∀ r, 2*height (out r) ≤ w*(w+1)) ∧
    ∀ (f : Input (Fin n) → Bool) (m : ℕ)
      (S : Fin m → Finset (Fin n)) (v : Fin m → Input (Fin n)),
      (∀ a, (S a).card ≤ w) →
      (∀ (x : Input (Fin n)) a b, (∀ i ∈ S a, x i = v a i) →
        (∀ i ∈ S b, x i = v b i) → a = b) →
      (∀ x, f x = true ↔ ∃ a, ∀ i ∈ S a, x i = v a i) →
      ∀ x, (out (fun j => f (z j))).run x = f x

theorem accepted (n w : ℕ) : Task n w := by
  have t := nonadaptive (Fin n) w
  simp only [Questions,Record,label,Direct.Oracle.count,many,bits,Fintype.card_fin] at t
  obtain ⟨z,D,bound,ok⟩ := t
  refine ⟨z,D,bound,?_⟩
  intro f m S v widths unique valid
  exact ok f (narrow (P := S) (v := v) ⟨widths,unique,valid⟩)

#print axioms accepted
#print axioms Direct.Oracle.compiles
#print axioms Direct.Oracle.class_bound
#print axioms Direct.Oracle.separates
#print axioms Direct.Oracle.nonadaptive

end CheckExact
