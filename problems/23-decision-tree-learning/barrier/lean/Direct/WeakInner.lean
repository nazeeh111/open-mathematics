import Direct.Characters

/-! Inner product on an affine fiber, including correlation with any affine output. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

open Direct.Parity (sign sign_add sign_sum)
abbrev Pair := Bit × Bit
abbrev Block (t : ℕ) := Fin t → Pair

variable {t : ℕ}

structure Aff (t : ℕ) where
  weights : Block t
  base : Bit

def term (a x : Pair) := a.1*x.1 + a.2*x.2

def quad (x : Pair) := x.1*x.2

def eval (a : Aff t) (x : Block t) := a.base + ∑ i, term (a.weights i) (x i)

def ip (x : Block t) := ∑ i, quad (x i)

def combine (a b : Aff t) : Aff t :=
  ⟨fun i => a.weights i + b.weights i, a.base + b.base⟩

theorem combined (a b : Aff t) (x : Block t) :
    eval (combine a b) x = eval a x + eval b x := by
  have add (u v z : Pair) : term (u+v) z = term u z + term v z := by
    simp only [term,Prod.fst_add,Prod.snd_add]
    ring
  simp only [eval,combine,add,sum_add_distrib]
  ring

def tally (r x : Block t) : ℤ :=
  ∏ i, sign (quad (x i) + term (r i) (x i))

theorem single_pair (r : Pair) :
    |∑ x : Pair, sign (quad x + term r x)| = 2 := by
  have parts (f : Pair → ℤ) : ∑ x, f x = f (0,0) + f (0,1) + f (1,0) + f (1,1) := by
    have both : (univ : Finset Bit) = {0,1} := by decide
    rw [Fintype.sum_prod_type,both]
    simp [show (0:Bit) ≠ 1 by decide,add_assoc]
  rw [parts]
  revert r
  decide

theorem total (a : Aff t) :
    |∑ x : Block t, sign (ip x + eval a x)| = (2:ℤ)^t := by
  have h (x : Block t) : sign (ip x + eval a x) = sign a.base * tally a.weights x := by
    have e : ip x + eval a x = a.base +
        ∑ i, (quad (x i) + term (a.weights i) (x i)) := by
      rw [sum_add_distrib,ip,eval]; ring
    rw [e,sign_add,sign_sum]
    rfl
  simp_rw [h]
  have eq : (∑ x : Block t, tally a.weights x) =
      ∏ i, ∑ y : Pair, sign (quad y + term (a.weights i) y) := by
    exact (Fintype.prod_sum (fun (i : Fin t) (y : Pair) =>
      sign (quad y + term (a.weights i) y))).symm
  rw [← mul_sum,eq,abs_mul,abs_prod]
  have sg : |sign a.base| = 1 := by unfold sign; split <;> norm_num
  simp [sg,single_pair]

def passed (E : List (Aff t)) (x : Block t) : Prop :=
  ∀ e ∈ E, eval e x = 0

def count (E : List (Aff t)) (a : Aff t) : ℤ :=
  ∑ x : Block t, if passed E x then sign (ip x + eval a x) else 0

theorem split_count (E : List (Aff t)) (a c : Aff t) :
    2 * count (c :: E) a = count E a + count E (combine a c) := by
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  have cond : passed (c :: E) x ↔ eval c x = 0 ∧ passed E x := by simp [passed]
  have e : ip x + eval (combine a c) x = ip x + eval a x + eval c x :=
    by rw [combined,add_assoc]
  rw [e,sign_add (ip x + _),if_congr cond rfl rfl]
  by_cases h : passed E x <;> by_cases b : eval c x = 0 <;>
    simp [h,b,sign]
  split <;> ring

/-- Any list of affine equations is allowed. The sum is unnormalized.
The conclusion also permits an affine phase in the correlation. -/
theorem restricted (E : List (Aff t)) (a : Aff t) :
    |count E a| ≤ (2:ℤ)^t := by
  induction E generalizing a with
  | nil =>
    have h : count [] a = ∑ x : Block t, sign (ip x + eval a x) := by simp [count,passed]
    rw [h,total]
  | cons c E ih =>
    have p := abs_le.mp (ih a)
    have q := abs_le.mp (ih (combine a c))
    have h := split_count E a c
    rw [abs_le]
    omega

end Direct.Weak
