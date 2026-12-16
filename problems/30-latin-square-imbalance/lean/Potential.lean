import LeastResidue
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Rev

/-! # Charging the short multiples

A block of length q can be used at most ⌊n/(q r)⌋ times, where r
is the least absolute residue of cq modulo n+1. After summing over
the multipliers we count ordered triples with product at most n.
-/

namespace Balance.Interval
open Finset
variable {n c B q : ℕ}

def weight (n c B : ℕ) (i : Fin n) :=
  min B (n / near n c (i.val+1)) / (i.val+1)

def potential (n c B : ℕ) := ∑ i : Fin n, weight n c B i

theorem Closest.decrease (h : Closest n c B q) (hB : B ≤ n) :
    potential n c (B-q) < potential n c B := by
  have hq := h.pos
  have hq' := h.le
  apply sum_lt_sum
  · exact fun i _ => Nat.div_le_div_right (min_le_min (Nat.sub_le _ _) le_rfl)
  let i : Fin n := ⟨q-1,by omega⟩
  refine ⟨i,mem_univ _,?_⟩
  have he : i.val+1 = q := by unfold i; simp [Nat.sub_add_cancel hq]
  have hu : B ≤ n / near n c q := (Nat.le_div_iff_mul_le h.nonzero).mpr h.small
  unfold weight
  rw [he, min_eq_left hu, min_eq_left ((Nat.sub_le B q).trans hu)]
  have ht := Nat.add_div_right (B-q) hq
  rw [Nat.sub_add_cancel hq'] at ht
  omega

def multiply (hp : (n+1).Prime) (a x : Fin n) : Fin n :=
  ⟨value n (a.val+1) (x.val+1)-1, by
    have hmin := hp.two_le
    have := value_le n (a.val+1) (x.val+1)
    omega⟩

theorem mul_val (hp : (n+1).Prime) (a x : Fin n) :
    (multiply hp a x).val+1 = value n (a.val+1) (x.val+1) := by
  apply Nat.sub_add_cancel
  exact value_pos hp (by omega) (by omega) (by omega) (by omega)

theorem mul_commuted (hp : (n+1).Prime) (a x : Fin n) :
    multiply hp a x = multiply hp x a := by
  apply Fin.ext
  apply Nat.add_right_cancel (m := 1)
  rw [mul_val, mul_val, value, value, Nat.mul_comm]

theorem mul_bij (hp : (n+1).Prime) (a : Fin n) : Function.Bijective (multiply hp a) := by
  apply Finite.injective_iff_bijective.mp
  intro i j he
  have he' : value n (a.val+1) (i.val+1) = value n (a.val+1) (j.val+1) := by
    rw [← mul_val hp, ← mul_val hp, he]
  have hco := Nat.coprime_of_lt_prime (Nat.succ_pos a.val) (by omega) hp
  have hr := Nat.ModEq.cancel_left_of_coprime hco.gcd_eq_one
    (show (a.val+1)*(i.val+1) ≡ (a.val+1)*(j.val+1) [MOD n+1] from he')
  have e := hr.eq_of_lt_of_lt (by omega) (by omega)
  exact Fin.ext (by omega)

def divisors (n t : ℕ) := ∑ i : Fin n, t / (i.val+1)
def triples (n : ℕ) := ∑ i : Fin n, divisors n (n/(i.val+1))

private lemma dyadic (t d n : ℕ) (hn : n < 2^d) :
    (∑ i ∈ range n, t/(i+1)) ≤ t*d := by
  induction d generalizing n with
  | zero =>
    have h : n = 0 := by norm_num at hn; omega
    simp [h]
  | succ d ih =>
    rw [pow_succ] at hn
    by_cases small : n < 2^d
    · exact (ih n small).trans (Nat.mul_le_mul_left t (by omega))
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    let k := 2^d-1
    have hk : k < 2^d := by unfold k; omega
    have hl : n-k ≤ 2^d := by unfold k; omega
    have h₂ : (∑ i ∈ range (n-k), t/(k+i+1)) ≤ t := by
      calc
        _ ≤ ∑ _i ∈ range (n-k), t/2^d :=
          sum_le_sum (fun i _ => Nat.div_le_div_left (by unfold k; omega) hp)
        _ = n.sub k * (t/2^d) := by simp
        _ ≤ 2^d * (t/2^d) := Nat.mul_le_mul_right _ hl
        _ ≤ t := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have eq := sum_range_add (fun i => t/(i+1)) k (n-k)
    rw [Nat.add_sub_of_le (by omega : k ≤ n)] at eq
    rw [eq, Nat.mul_succ]
    exact Nat.add_le_add (ih k hk) h₂

theorem divisors_le (n t : ℕ) : divisors n t ≤ t*(Nat.log 2 n+1) := by
  unfold divisors
  rw [Fin.sum_univ_eq_sum_range (fun i => t/(i+1))]
  exact dyadic t _ n (Nat.lt_pow_succ_log_self (by decide) n)

theorem triples_le (n : ℕ) : triples n ≤ n*(Nat.log 2 n+1)^2 := by
  calc
    _ ≤ ∑ i : Fin n, (n/(i.val+1))*(Nat.log 2 n+1) :=
      sum_le_sum (fun _ _ => divisors_le _ _)
    _ = divisors n n * (Nat.log 2 n+1) := by rw [divisors, sum_mul]
    _ ≤ n*(Nat.log 2 n+1)^2 := by
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (divisors_le _ _)

private lemma fixed_q (hp : (n+1).Prime) (i : Fin n) (B : ℕ) :
    (∑ a : Fin n, weight n (a.val+1) B i) ≤ 2 * divisors n (n/(i.val+1)) := by
  let f := fun j : Fin n => n/(i.val+1)/(j.val+1)
  have haux (a : Fin n) :
      weight n (a.val+1) B i ≤ f (multiply hp i a) + f (Fin.revPerm (multiply hp i a)) := by
    let j := multiply hp i a
    have e : value n (a.val+1) (i.val+1) = j.val+1 := by
      rw [← mul_val hp, mul_commuted hp a]
    have er : n+1-(j.val+1) = (Fin.revPerm j).val+1 := by
      change _ = j.rev.val + 1
      rw [Fin.val_rev]
      omega
    unfold weight near
    apply le_trans (Nat.div_le_div_right (min_le_right _ _))
    rw [e, er, Nat.div_div_eq_div_mul, Nat.mul_comm _ (i.val+1),
      ← Nat.div_div_eq_div_mul]
    change _ ≤ f j + f (Fin.revPerm j)
    unfold f
    rcases le_total (j.val+1) ((Fin.revPerm j).val+1) with h|h
    · rw [min_eq_left h]
      exact Nat.le_add_right _ _
    rw [min_eq_right h]
    exact Nat.le_add_left _ _
  apply le_trans (sum_le_sum fun a _ => haux a)
  rw [sum_add_distrib, Fintype.sum_bijective _ (mul_bij hp i) _ f (fun _ => rfl),
    Fintype.sum_bijective _ (Fin.revPerm.bijective.comp (mul_bij hp i))
      (fun a => f (Fin.revPerm (multiply hp i a))) f (fun _ => rfl),
    two_mul]
  exact le_rfl

theorem potential_total (hp : (n+1).Prime) (B : ℕ) :
    (∑ a : Fin n, potential n (a.val+1) B) ≤ 2*triples n := by
  unfold potential triples
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i _ => fixed_q hp i B

end Balance.Interval
