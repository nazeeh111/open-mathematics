import Order88Data

/-! Proof that the integer checker implies the unscaled dual inequality.
The constants in the machine comparison only offset signed quantities. -/

namespace Balance.Adjacent
open Finset

private lemma active_eq (b : ℕ) (f : ℕ → ℕ) (h : ∀ d, key b d = 2048 → f d = 0) :
    (active b f : ℤ) = ∑ d : R, (f d.val : ℤ) := by
  unfold active
  split
  · exact Cyclic.total_eq f 88
  · rename_i hh
    rw [sum_eq_single (44 : R)]
    · rfl
    · intro d _ hd
      rw [h, Nat.cast_zero]
      have e : d.val ≠ 44 := fun eq => hd (Fin.ext eq)
      simp [key, hh, Nat.beq_eq, e]
    · simp

def priceGrid (b : ℕ) (i j : R) := weight b (j - i).val

def bias (b : ℕ) : ℤ := 1048576 + 100 * ∑ d : R, (minus b d.val : ℤ)

lemma fee_le (b a : ℕ) : fee b a ≤ 1048576 := by
  have small (x y : ℕ) : digit 1024 x y ≤ 1048576 :=
    le_trans (Nat.mod_lt _ (by decide : 0 < 1024)).le (by decide)
  have large (x y : ℕ) : digit 1048576 x y ≤ 1048576 :=
    (Nat.mod_lt _ (by decide : 0 < 1048576)).le
  unfold fee
  split_ifs <;> first | apply large | apply small

private lemma parts (a y u : ℕ) (ha : a < 88) (hy : y < 88) (hu : u < 88)
    (h : |(u : ℤ)-a| ≤ 1) :
    (partN a y u : ℤ) = part a y u ∧ partN a y u ≤ 100 := by
  change (((if Nat.beq a y then 0 else if Nat.beq u y then a-y+(y-a)
    else 2*(u-y+(y-u))-(a-y+(y-a)) : ℕ) : ℤ) = part a y u ∧
    (if Nat.beq a y then 0 else if Nat.beq u y then a-y+(y-a)
    else 2*(u-y+(y-u))-(a-y+(y-a)) : ℕ) ≤ 100)
  unfold part
  simp only [Nat.beq_eq, abs_eq_max_neg]
  rw [abs_eq_max_neg] at h
  split_ifs <;> omega

private lemma word_easy (b d : ℕ) :
    (plus b d : ℤ) - (minus b d : ℤ) = weight b d ∧
      min (weight b d) 0 = -(minus b d : ℤ) := by
  change ((key b d - 2048 : ℕ) : ℤ) - ((2048 - key b d : ℕ) : ℤ) =
      weight b d ∧ min (weight b d) 0 = -((2048 - key b d : ℕ) : ℤ)
  unfold weight
  omega

private lemma tariff_eq (b : ℕ) :
    quota (priceGrid b) + 88 * (88 * bias b) = 88 * (tariff b : ℤ) := by
  have row (i : R) : ∑ j, goal (priceGrid b i j) = ∑ d : R, goal (weight b d.val) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => goal (priceGrid b i j))]
    refine sum_congr rfl fun d _ => ?_
    change goal (weight b ((i+d)-i).val) = _
    rw [add_sub_cancel_left]
  have term (d : ℕ) :
      (baseFee b d : ℤ) = goal (weight b d) + 8800 * (minus b d : ℤ) := by
    obtain ⟨hz,hm⟩ := word_easy b d
    change ((plus b d * 2610 + minus b d * 6188 : ℕ) : ℤ) = _
    rw [goal, hm]
    push_cast
    linarith only [hz]
  change quota (priceGrid b) + _ = 88 * ((92274688 + active b (baseFee b) : ℕ) : ℤ)
  unfold quota
  simp_rw [row]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    active_eq b _ (by intro d h; simp [baseFee, plus, minus, h])]
  simp_rw [term, sum_add_distrib, ← mul_sum]
  unfold bias
  push_cast
  ring

def localScore (b : ℕ) (i : R) (u : ℕ) : ℤ :=
  (∑ j : R, priceGrid b i j * part (profile b i.val) (profile b j.val) u) +
    fee b (profile b i.val) - fee b u

private lemma gate_eq (b : ℕ) (hf : ∀ i : R, profile b i.val < 88) (i : R) (u : ℕ)
    (hu : u < 88) (h : |(u : ℤ) - profile b i.val| ≤ 1) :
    (gate b i.val u : ℤ) = localScore b i u + bias b := by
  have term (d : R) :
      (costTerm b i.val u d.val : ℤ) =
        priceGrid b i (i+d) * part (profile b i.val) (profile b (i+d).val) u +
          100 * (minus b d.val : ℤ) := by
    let w := partN (profile b i.val) (profile b (i+d).val) u
    obtain ⟨hh,hl⟩ := parts _ _ _ (hf i) (hf (i+d)) hu h
    change ((plus b d.val * w + minus b d.val * (100-w) : ℕ) : ℤ) = _
    rw [priceGrid, add_sub_cancel_left, ← hh, ← (word_easy b d.val).1,
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hl]
    unfold w
    push_cast
    ring
  change ((active b (costTerm b i.val u) + (fee b (profile b i.val) +
    (1048576 - fee b u)) : ℕ) : ℤ) = _
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (fee_le _ _),
    active_eq b _ (by intro d hz; simp [costTerm, plus, minus, hz])]
  unfold localScore bias
  rw [← Equiv.sum_comp (Equiv.addLeft i)
    (fun j => priceGrid b i j * part (profile b i.val) (profile b j.val) u)]
  simp_rw [term, sum_add_distrib, ← mul_sum]
  simp only [Equiv.coe_addLeft]
  push_cast
  ring

private lemma larger_eq (x y : ℕ) : (larger x y : ℤ) = max (x:ℤ) y := by
  unfold larger
  simp only [Nat.ble_eq]
  split <;> omega

private lemma topGate_eq (b : ℕ) (hf : ∀ i : R, profile b i.val < 88) (i : R) :
    (topGate b i.val : ℤ) = peak 88 (profile b i.val) (localScore b i) + bias b := by
  have hi := hf i
  let a := profile b i.val
  have fst := gate_eq b hf i (a-1) (by unfold a; omega)
    (by unfold a; rw [abs_eq_max_neg]; omega)
  have mid := gate_eq b hf i a (hf i) (by unfold a; simp)
  change (larger (larger (gate b i.val (a-1)) (gate b i.val a))
    (if Nat.ble (a+2) 88 then gate b i.val (a+1) else gate b i.val a) : ℤ) =
      peak 88 a (localScore b i) + bias b
  rw [larger_eq, larger_eq, fst, mid, peak]
  simp only [Nat.ble_eq]
  by_cases e : a+1 < 88
  · rw [if_pos (show a+2 ≤ 88 by omega), if_pos e, gate_eq b hf i _ e
      (by unfold a; rw [abs_eq_max_neg]; omega)]
    omega
  · rw [if_neg (show ¬a+2 ≤ 88 by omega), if_neg e, mid]
    omega

theorem cap_eq (b : ℕ) (hf : ∀ i : R, profile b i.val < 88) :
    (limit b : ℤ) = cap (priceGrid b) (fun i => profile b i.val)
      (fun u => (fee b u : ℤ)) + 88*bias b := by
  rw [limit, Cyclic.total_eq]
  simp_rw [topGate_eq b hf, sum_add_distrib]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem tested_bound (b : ℕ) (hf : ∀ i : R, profile b i.val < 88)
    (hc : 11*limit b + 170*factor b + 1 ≤ 11*tariff b) :
    88*170*(factor b : ℤ) < 11*(quota (priceGrid b) - 88 * cap (priceGrid b)
      (fun i => profile b i.val) (fun u => (fee b u : ℤ))) := by
  have hx : 11*(limit b : ℤ) + 170*(factor b : ℤ) + 1 ≤ 11*(tariff b : ℤ) := by
    exact_mod_cast hc
  rw [cap_eq b hf] at hx
  linarith only [hx, tariff_eq b]

end Balance.Adjacent
