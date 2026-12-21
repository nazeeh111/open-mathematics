import Direct.FanSums

/-! Forcing high cost from many conjunction blocks. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

theorem all_high {u v : ℕ} (h : u ≤ v) : pass u (List.replicate v 1) = 1 := by
  induction v generalizing u with
  | zero => rw [show u = 0 by omega,pass]
  | succ v ih =>
    rw [List.replicate_succ,pass_cons,sub_self,zero_mul,zero_add,one_mul]
    exact ih (by omega)

theorem ones_cube (n a : ℕ) : cube n a (List.replicate n 1) := by
  apply scalar (List.length_replicate ..)
  exact fun x h => .inr (.inl (List.mem_replicate.mp h).2)

theorem force_charge {r t q a c : ℕ} {B : ℝ} (ha : r ≤ a)
    (h : envelope (q+t+r) a c (q+1) B) (_hb : 0 ≤ B) (enough : 1 ≤ c+t+r) :
    (3:ℝ)^r ≤ (if c = 0 then 2*B else B)^2 := by
  have test := conjunction_probe r t q a ha
  rw [show q+1 = 1+q by omega] at h
  unfold envelope at h
  split at h
  next z =>
    subst c
    have v := h _ _ (ones_cube _ _) test
    rw [all_high (by omega)] at v
    have eq (xs : List ℂ) : pass (1+q)
        (List.replicate q 1 ++ (List.replicate t 0 ++ xs)) = pass 1 xs :=
      (add_ones 0 1 _ q).trans (add_zeroes 0 1 xs t)
    rw [eq] at v
    rw [if_pos rfl,← and_square r]
    exact pow_le_pow_left₀ (norm_nonneg _) v 2
  next z =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
    have v := h _ test
    rw [add_ones,add_zeroes,gap_one,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at v
    rw [if_neg z,← and_square r]
    exact pow_le_pow_left₀ (norm_nonneg _) v 2

theorem side_cost {s a c q w : ℕ} {B : ℝ} (ha : a ≤ s)
    (h : envelope s a c (q+1) B) (hb : 0 ≤ B)
    (limit : B^2 < (2:ℝ)^(w+1)) :
    a ≤ q + w + if c = 0 then 1 else 0 := by
  by_cases e : a ≤ q+w
  · exact e.trans (Nat.le_add_right _ _)
  let r := a-q
  let t := s-a
  have x : (3:ℝ)^r ≤ (if c = 0 then 2*B else B)^2 := by
    refine force_charge (q := q) (a := a) (t := t)
      (by dsimp [r];omega) ?_ hb (by dsimp [t,r];omega)
    rwa [show q+t+r = s by dsimp [t,r];omega]
  by_cases z : c = 0
  · rw [if_pos z] at x ⊢
    by_contra u
    have v : (3:ℝ)^(w+2) ≤ 4 * B^2 := by
      refine le_trans (pow_le_pow_right₀ (by norm_num)
        (show w+2 ≤ r by dsimp [r];omega)) ?_
      nlinarith [x]
    have l : (2:ℝ)^w ≤ 3^w := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [pow_add] at v
    rw [pow_succ (2:ℝ) w] at limit
    linarith [show 0 ≤ (2:ℝ)^w by positivity]
  · rw [if_neg z] at x
    have p : (2:ℝ)^(w+1) ≤ 3^r :=
      (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 3 by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (by dsimp [r];omega))
    exact False.elim ((not_lt_of_ge (p.trans x)) limit)

end Direct.Fan
