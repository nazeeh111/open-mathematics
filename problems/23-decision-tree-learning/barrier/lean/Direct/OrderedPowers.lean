import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-! A positive idempotent power, with no cancellativity assumption. -/

open scoped Classical
namespace Direct.Ordered
variable {M : Type} [Monoid M]

theorem idempotent_power [Fintype M] (x : M) :
    ∃ k : ℕ, x^(k+1) * x^(k+1) = x^(k+1) := by
  have not_inj : ¬ Function.Injective (fun i : Fin (Fintype.card M + 1) => x^i.val) := by
    intro h
    have too := Fintype.card_le_of_injective _ h
    rw [Fintype.card_fin] at too
    omega
  have rep : ∃ a d : ℕ, 0 < d ∧ x^(a+d) = x^a := by
    by_contra no
    apply not_inj
    intro i j h
    change x^i.val = x^j.val at h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (no ⟨i.val,j.val-i.val,by omega,by rw [Nat.add_sub_of_le lt.le,h]⟩).elim
    · exact eq
    · exact (no ⟨j.val,i.val-j.val,by omega,by rw [Nat.add_sub_of_le gt.le,h]⟩).elim
  obtain ⟨a,d,dp,eq⟩ := rep
  let n := (a+1)*d
  have ge : a+1 ≤ n := Nat.le_mul_of_pos_right _ dp
  have h : x^(n+d) = x^n := by
    calc
      _ = x^((a+d)+(n-a)) := by congr 1; omega
      _ = x^a * x^(n-a) := by rw [pow_add,eq]
      _ = x^n := by rw [← pow_add,Nat.add_sub_of_le (by omega : a ≤ n)]
  have go (j : ℕ) : x^(n+j*d) = x^n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← add_assoc,pow_add,ih,← pow_add,h]
  refine ⟨n-1,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),← pow_add]
  exact go (a+1)

theorem repeat_right {p x : M} (eq : p*x = p) (n : ℕ) : p * x^n = p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,ih,eq]

theorem repeat_left {p x : M} (eq : x*p = p) (n : ℕ) : x^n * p = p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_assoc,eq,ih]

theorem cross (a b : M) (n : ℕ) : a * (b*a)^n = (a*b)^n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,ih,pow_succ]
    simp only [mul_assoc]

end Direct.Ordered
