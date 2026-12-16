import PrimeTable
import Tuning

/-! # The finite upper bound for the prime construction

For every row the other rows are parametrized by the multiplier. The
discrepancy estimate is needed only for an upper bound on the positive
part of the signed deviations.
-/

namespace Balance.Prime
open Finset Interval Fold
variable {n b : ℕ}

lemma ordinary (hp : (n+1).Prime) (hn : 2 ≤ n) (hb : 2*b ≤ n) (r c : Fin n)
    (hc : 0 < c.val) (hc' : c.val+1 < n) :
    (design hp hb).centered r (multiply hp c r) =
      (n:ℤ) - 6*b + 6*(#(hits n (c.val+1) b b):ℤ) := by
  let a := c.val+1
  have ha : InvertibleSlope (n+1) a := unit_nat hp (by unfold a; omega) (by unfold a; omega)
  have hu : InvertibleSlope (n+1) (1+(a:ℤ)) := by
    have h := unit_nat (a := 1+a) hp (by omega) (by unfold a; omega)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hv : InvertibleSlope (n+1) (1-(a:ℤ)) := by
    have h := slope_minus (unit_nat (a := c.val) hp hc (by omega))
    rw [show 1-(a:ℤ)= -(c.val:ℤ) by unfold a; omega]
    exact h
  have he := compression b (by omega) ha
  have hr := raw_generic (p := n+1) b a (two_unit hp hn) ha hu hv
  have hz := specified hp hb r c a (Int.ModEq.refl _)
  rw [inside_hits a (by omega), paired_sum _ hz] at he
  change (design hp hb).centered r (multiply hp c r) =
      (n:ℤ) - 6*b + 6*(#(hits n a b b):ℤ)
  unfold Layout.centered
  push_cast at hr
  linarith

lemma exceptional (hp : (n+1).Prime) (hn : 2 ≤ n) (hb : 2*b ≤ n) (r c : Fin n)
    (hc : c.val+1 = n) :
    (design hp hb).D r (multiply hp c r) = (n:ℤ) + 2*b*((n:ℤ)-1-b) := by
  have hz := specified hp hb r c (-1) (by
    rw [Int.modEq_iff_dvd]
    exact ⟨1,by omega⟩)
  have hi := reduced_minus (two_unit hp hn) b (by omega)
  rw [paired_sum _ hz] at hi
  push_cast at hi
  linarith

lemma signed_bound (hp : (n+1).Prime) (hn : 2 ≤ n) (hb : 2*b ≤ n)
    (h₀ : 0 ≤ bias n b) (h₁ : bias n b < 6*((n:ℤ)+1)) (r c : Fin n)
    (hc : 0 < c.val) :
    (design hp hb).centered r (multiply hp c r) ≤ allow n b c := by
  unfold bias at *
  by_cases h : c.val+1 = n
  · rw [Layout.centered, exceptional hp hn hb r c h, allow, if_pos h]
    linarith [show 0 ≤ (potential n (c.val+1) b:ℤ) by omega,
      show 0 ≤ (b:ℤ) by omega]
  have hh := discrepancy hp (c := c.val+1) (by omega) (by omega) b (by omega : b ≤ n)
  have hcount : ((n:ℤ)+1)*#(hits n (c.val+1) b b) ≤
      (b:ℤ)*b + ((n:ℤ)+1)*potential n (c.val+1) b := by exact_mod_cast hh
  rw [ordinary hp hn hb r c hc (by omega), allow, if_neg h]
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<(n:ℤ)+1 by omega)
  linarith

lemma row_bound (hp : (n+1).Prime) (hn : 2 ≤ n) (hb : 2*b ≤ n)
    (h₀ : 0 ≤ bias n b) (h₁ : bias n b < 6*((n:ℤ)+1)) (r : Fin n) :
    (∑ t, if t = r then 0 else |(design hp hb).centered r t|) ≤
      2*(9*(n:ℤ)+12*(triples n:ℤ)) := by
  let P := design hp hb
  let f (t : Fin n) := if t = r then 0 else |P.centered r t|
  let g (t : Fin n) := if t = r then 0 else P.centered r t
  have hsum : ∑ t, g t = 0 := P.centered_off r
  have reindex : (∑ t, f t) = ∑ c, (f (multiply hp c r)+g (multiply hp c r)) := by
    rw [Fintype.sum_bijective (fun c => multiply hp c r)
      (by simp_rw [fun c => mul_commuted hp c r]; exact mul_bij hp r)
      _ (fun t => f t+g t) (fun _ => rfl), sum_add_distrib, hsum, add_zero]
  change (∑ t, f t) ≤ _
  rw [reindex]
  apply le_trans _ (mul_le_mul_of_nonneg_left (budget hp b) (by decide : (0:ℤ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  have hpos : 0 ≤ allow n b c := by unfold allow; split <;> omega
  unfold f g
  by_cases he : multiply hp c r = r
  · simp only [if_pos he]; omega
  · have hc : 0 < c.val := by
      rw [mul_ident] at he
      omega
    have hh : P.centered r (multiply hp c r) ≤ allow n b c :=
      signed_bound hp hn hb h₀ h₁ r c hc
    rw [if_neg he, if_neg he, abs_eq_max_neg]
    omega

theorem finite_bound (hp : (n+1).Prime) (hn : 2 ≤ n) (hb : 2*b ≤ n)
    (h₀ : 0 ≤ bias n b) (h₁ : bias n b < 6*((n:ℤ)+1)) :
    (design hp hb).imbalance ≤ (n:ℚ)*(3*n+4*triples n) := by
  have he := sum_le_sum (s := univ) fun r _ => row_bound hp hn hb h₀ h₁ r
  rw [Layout.off_abs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have he' : (design hp hb).triple ≤ 3*(n:ℤ)*(3*n+4*triples n) := by linarith
  have hr : ((design hp hb).triple:ℚ) ≤ 3*(n:ℚ)*(3*n+4*triples n) := by exact_mod_cast he'
  unfold Layout.imbalance
  linarith

theorem prime_bound (hp : (n+1).Prime) (he : n % 2 = 0) :
    ∃ (L : Fin n → Fin n → Fin n) (h : IsLatin L),
      (layoutOf h).imbalance ≤ (n:ℚ)*(3*n+4*triples n) ∧
      (layoutOf h).imbalance ≤ (n:ℚ)^2*(3+4*((Nat.log 2 n:ℚ)+1)^2) := by
  have hn : 2 ≤ n := by have := hp.two_le; omega
  obtain ⟨b,hb,h₀,h₁⟩ := tune hn he
  let P := design hp hb
  have same : (layoutOf P.latin).imbalance = P.imbalance := by
    simp only [Layout.imbalance, Layout.triple, Layout.centered, Layout.D, Layout.recover]
  refine ⟨P.square,P.latin,?_⟩
  rw [same]
  have hfirst := finite_bound hp hn hb h₀ h₁
  refine ⟨hfirst, hfirst.trans ?_⟩
  have h : (triples n:ℚ) ≤ (n:ℚ)*((Nat.log 2 n:ℚ)+1)^2 := by exact_mod_cast triples_le n
  calc
    _ ≤ (n:ℚ)*(3*n+4*((n:ℚ)*((Nat.log 2 n:ℚ)+1)^2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = _ := by ring

end Balance.Prime
