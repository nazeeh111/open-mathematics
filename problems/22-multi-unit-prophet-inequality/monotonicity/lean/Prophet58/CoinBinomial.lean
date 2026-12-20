import Prophet58.CoinMoments
import Mathlib.Tactic.FieldSimp

/-! The stop-loss premium at an integral binomial mean is the variance
times the mass at that mean. -/
namespace Prophet58.Coin
noncomputable section
open Polynomial

def hit (r i : ℕ) : ℝ := if i=r then 1 else 0
def tail (r i : ℕ) : ℝ := if r ≤ i then 1 else 0

theorem weighted (p : ℝ) (n : ℕ) (h : ℕ → ℝ) :
    expect (fun i => (i:ℝ)*h i) (ber p ^ (n+1)) =
      (n+1:ℝ)*p*expect (fun i => h (i+1)) (ber p ^ n) := by
  induction n generalizing h with
  | zero =>
    rw [pow_succ',on_trial,pow_zero,on_one,on_one,on_one]
    norm_num
  | succ n ih =>
    let u := fun i : ℕ => h (i+1)
    have v : expect (fun i => ((i+1:ℕ):ℝ)*h (i+1)) (ber p ^ (n+1)) =
        expect (fun i => (i:ℝ)*u i) (ber p ^ (n+1)) +
        expect u (ber p ^ (n+1)) := by
      simpa [u,add_mul] using linear (ber p ^ (n+1)) (fun i => (i:ℝ)*u i) u 1 1
    rw [pow_succ' (ber p) (n+1),on_trial,ih h,v,ih u]
    rw [pow_succ' (ber p) n]
    simp only [u,on_trial,Nat.cast_succ]
    ring

theorem hit_coeff (P : ℝ[X]) (r : ℕ) : expect (hit r) P = P.coeff r := by
  induction P using Polynomial.induction_on' with
  | add a b u v => rw [map_add,u,v,coeff_add]
  | monomial n a =>
    rw [on_atom,coeff_monomial]
    simp [hit,eq_comm]

theorem tail_diff (P : ℝ[X]) (r : ℕ) :
    expect (fun i => tail r (i+1)) P =
      expect (tail r) P + expect (fun i => hit r (i+1)) P := by
  have e (i : ℕ) : tail r (i+1) = tail r i + hit r (i+1) := by
    unfold tail hit
    split_ifs <;> first | omega | norm_num
  simpa only [one_mul,← e] using linear P (tail r) (fun i => hit r (i+1)) 1 1

theorem excess (P : ℝ[X]) (r : ℕ) :
    expect (above r) P = expect (fun i => (i:ℝ)*tail r i) P - r*expect (tail r) P := by
  have e (i : ℕ) : 1*((i:ℝ)*tail r i)+(-(r:ℝ))*tail r i = above r i := by
    unfold tail above
    by_cases h : r ≤ i
    · simp [h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h : (r:ℝ) ≤ i)),sub_eq_add_neg]
    · simp [h,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h) : (i:ℝ) ≤ r))]
  have v := linear P (fun i => (i:ℝ)*tail r i) (tail r) 1 (-(r:ℝ))
  simp only [e] at v
  simpa only [one_mul,neg_mul,sub_eq_add_neg] using v

theorem at_mean (n r : ℕ) (p : ℝ) (e : (n+1:ℝ)*p = r) :
    expect (above r) (ber p ^ (n+1)) =
      r*(1-p)*(ber p ^ (n+1)).coeff r := by
  have a := weighted p n (hit r)
  have u : (fun i : ℕ => (i:ℝ)*hit r i) = fun i => (r:ℝ)*hit r i := by
    funext i
    by_cases hi : i=r <;> simp [hit,hi]
  have t := linear (ber p ^ (n+1)) (hit r) (hit r) r 0
  simp only [zero_mul,add_zero] at t
  rw [u,t,hit_coeff,e] at a
  have f := congrArg (fun v : ℝ => (1-p)*v) a
  rw [excess,weighted,e]
  rw [pow_succ' (ber p) n] at f ⊢
  rw [on_trial,tail_diff]
  dsimp only at f
  linarith only [f]

theorem coefficient (k m : ℕ) {p : ℝ} (h : 0 < p) :
    (ber p ^ (k+m)).coeff k =
       ((k+m).choose m:ℝ)*p^k*(1-p)^m := by
  have f : ber p = C p * (X+C ((1-p)/p)) := by
    rw [mul_add,← map_mul,mul_div_cancel₀ _ h.ne',ber,add_comm]
  rw [f,mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow,
      Nat.add_sub_cancel_left,div_pow,pow_add,Nat.choose_symm_add (a := k) (b := m)]
  field_simp [h.ne']
  ring

end
end Prophet58.Coin
