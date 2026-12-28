import Direct.FairMass

/-! Revealing a partly known outer bit has a cost equal to the increase
in its absolute conditional bias. The split may depend on the entire
history of all the blocks. -/

open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 1000000
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Freeze all but one coordinate of a ternary product law. -/
abbrev Others (i : I) := {j : I // j ≠ i} → Pin

def join (i : I) (t : Others i) (b : Pin) : Box I :=
  (Equiv.piSplitAt i (fun _ => Pin)).symm (b,t)

omit [Fintype I] in
theorem join_at (i : I) (t : Others i) (b : Pin) : join i t b i = b := by
  simp [join,Equiv.piSplitAt_symm_apply]

omit [Fintype I] in
theorem join_else {i j : I} (h : j ≠ i) (t : Others i) (b : Pin) :
    join i t b j = t ⟨j,h⟩ := by
  simp [join,Equiv.piSplitAt_symm_apply,h]

omit [Fintype I] in
theorem join_set (i : I) (t : Others i) (b : Bool) :
    set (join i t none) i b = join i t (some b) := by
  funext j
  by_cases e : j = i
  · subst j; simp [set,join_at]
  simp [set,Function.update_of_ne e,join_else e]

def remass (x : I → ℚ) (i : I) (t : Others i) : ℚ :=
  ∏ j ∈ univ.erase i, atom (x j) (join i t none j)

theorem mass_join (x : I → ℚ) (i : I) (t : Others i) (b : Pin) :
    mass x (join i t b) = remass x i t * atom (x i) b := by
  unfold mass remass
  rw [← mul_prod_erase _ _ (mem_univ i),join_at,mul_comm]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp only [join_else (mem_erase.mp hj).1]

theorem expand (x : I → ℚ) (i : I) (A : Box I → ℚ) :
    extend A x =
      ∑ t : Others i, remass x i t * ∑ b, atom (x i) b * A (join i t b) := by
  let e := Equiv.piSplitAt i (fun _ => Pin)
  calc
    _ = ∑ z : Pin × Others i, mass x (e.symm z) * A (e.symm z) :=
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      apply sum_congr rfl
      intro t _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      change mass x (join i t b) * A (join i t b) = _
      rw [mass_join,mul_assoc]

theorem remass_sum (x : I → ℚ) (i : I) : ∑ t : Others i, remass x i t = 1 := by
  have h := expand x i (fun _ => 1)
  simp only [extend,mul_one,atom_sum,mass_sum] at h
  exact h.symm

theorem remass_other {x y : I → ℚ} {i : I}
    (h : ∀ j, j ≠ i → y j = x j) (t : Others i) :
    remass y i t = remass x i t := by
  refine prod_congr rfl ?_
  intro j hj
  rw [h j (mem_erase.mp hj).1]

def curve (A : Box I → ℚ) (i : I) (t : Others i) : ℚ :=
  A (join i t (some false)) + A (join i t (some true)) - 2*A (join i t none)

theorem change_one (A : Box I → ℚ) {x y z : I → ℚ} {i : I}
    (hy : ∀ j, j ≠ i → y j = x j) (hz : ∀ j, j ≠ i → z j = x j)
    (h : y i + z i = 2*x i) :
    extend A y + extend A z - 2 * extend A x =
      ∑ t : Others i, remass x i t *
        ((|y i|+|z i|-2*|x i|) * curve A i t / 2) := by
  rw [expand y i, expand z i, expand x i, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [remass_other hy, remass_other hz]
  have e := atom_change (fun b => A (join i t b)) h
  unfold curve
  rw [← e]
  ring

theorem extend_mart (A : Box I → ℚ)
    (mart : ∀ r i, r i = none → A (set r i false) + A (set r i true) = 2 * A r)
    {x y z : I → ℚ} {i : I}
    (hy : ∀ j, j ≠ i → y j = x j) (hz : ∀ j, j ≠ i → z j = x j)
    (h : y i + z i = 2*x i) :
    extend A y + extend A z = 2 * extend A x := by
  rw [← sub_eq_zero, change_one A hy hz h]
  refine sum_eq_zero ?_
  intro t _
  have a := mart (join i t none) i (join_at i t none)
  rw [join_set,join_set] at a
  simp [curve,a]

theorem extend_price (P : Box I → ℚ)
    (step : ∀ r i, r i = none → P (set r i false) + P (set r i true) ≤ 2*P r+2)
    {x y z : I → ℚ} {i : I} (hx : ∀ j, |x j| ≤ 1)
    (hy : ∀ j, j ≠ i → y j = x j) (hz : ∀ j, j ≠ i → z j = x j)
    (h : y i + z i = 2*x i) :
    extend P y + extend P z - 2 * extend P x ≤ |y i|+|z i|-2*|x i| := by
  rw [change_one P hy hz h]
  let d := |y i|+|z i|-2*|x i|
  calc
    _ ≤ ∑ t : Others i, remass x i t * d := by
      apply sum_le_sum
      intro t _
      have r : 0 ≤ remass x i t := prod_nonneg fun j _ => atom_pos (hx j) _
      apply mul_le_mul_of_nonneg_left _ r
      have a := step (join i t none) i (join_at i t none)
      rw [join_set,join_set] at a
      have b : curve P i t ≤ 2 := by unfold curve; linarith
      have c := mul_le_mul_of_nonneg_left b (abs_gain h)
      unfold d
      linarith
    _ = _ := by rw [← sum_mul,remass_sum,one_mul]

end Direct.UniformCost
