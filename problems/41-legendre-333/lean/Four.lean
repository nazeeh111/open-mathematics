import Span

/-! Two exclusions for the four-letter terminal cases. -/
namespace Legendre.Trip.Four
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def cross (x y : C → ℤ) (d : C) : ℤ := ∑ i, x i * y (i+d)

theorem mass (x y : C → ℤ) :
    ∑ d, cross x y d = (∑ i, x i) * (∑ i, y i) := by
  unfold cross
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (x i * ·) (Equiv.sum_comp (Equiv.addLeft i) y)

theorem reverse (x y : C → ℤ) (d : C) :
    cross x y (-d) = cross y x d := by
  have h : ∑ i, x (i+d) * y (i+d+ -d) = cross x y (-d) :=
    Equiv.sum_comp (Equiv.addRight d) (fun i => x i * y (i+ -d))
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [add_neg_cancel_right, mul_comm]

theorem support_sym (w : C → ℤ) (d : C) :
    cross w (fun i => 1-w i) (-d) = cross w (fun i => 1-w i) d := by
  have h : ∑ i, w (i+d) = ∑ i, w i :=
    Equiv.sum_comp (Equiv.addRight d) w
  rw [reverse]
  simp only [cross,sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,h]

theorem four_dvd (f : C → ℤ) (z : f 0=0) (sy : ∀ d, f (-d) = f d)
    (ev : ∀ d, 2 ∣ f d) : 4 ∣ ∑ d, f d := by
  let g (i : C) := if i.val ≤ 18 then f i else 0
  have rule : ∀ i : C, i ≠ 0 → ((-i).val ≤ 18 ↔ ¬ (i.val ≤ 18)) := by decide
  have split (i : C) : f i = g i + g (-i) := by
    by_cases hi : i=0
    · simp [g,hi,z]
    simp only [g,sy,rule i hi]
    by_cases e : i.val ≤ 18 <;> simp [e]
  have t : 2 ∣ ∑ i, g i := by
    apply dvd_sum
    intro i _
    dsimp [g]
    split
    · exact ev i
    · exact dvd_zero 2
  let negation : C ≃ C := ⟨fun i => -i, fun i => -i, neg_neg, neg_neg⟩
  have n : ∑ i, g (-i) = ∑ i, g i := Equiv.sum_comp negation g
  have eq : ∑ d, f d = ∑ d, (g d + g (-d)) :=
    sum_congr rfl (fun i _ => split i)
  rw [eq,sum_add_distrib,n]
  omega

/-- Complementary trit words with even cross-correlation under reflection. -/
theorem parity (x y : C → ℤ)
    (letters : ∀ i, (x i = 0 ∧ (y i=1 ∨ y i= -1)) ∨
                     (y i = 0 ∧ (x i=1 ∨ x i= -1)))
    (sy : ∀ d, cross x y (-d) = cross x y d) :
    4 ∣ (∑ i, x i) * (∑ i, y i) - (∑ i, x i ^ 2) * (∑ i, y i ^ 2) := by
  let w (i : C) := x i ^ 2
  let v (i : C) := y i ^ 2
  have hv : v = fun i => 1-w i := by
    funext i
    rcases letters i with ⟨a,b|b⟩ | ⟨b,a|a⟩ <;> simp [v,w,a,b]
  rw [← mass x y, ← mass (fun i => x i ^ 2) (fun i => y i ^ 2),← sum_sub_distrib]
  change 4 ∣ ∑ d, (cross x y d - cross w v d)
  apply four_dvd
  · rw [cross,cross,← sum_sub_distrib]
    apply sum_eq_zero
    intro i _
    rcases letters i with ⟨a,_⟩|⟨a,_⟩ <;> simp [w,v,a]
  · intro d
    rw [sy,hv,support_sym]
  · intro d
    rw [cross,cross,← sum_sub_distrib]
    apply dvd_sum
    intro i _
    have hx : x i = 0 ∨ x i = 1 ∨ x i = -1 :=
      (letters i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have hy : y (i+d) = 0 ∨ y (i+d) = 1 ∨ y (i+d) = -1 :=
      (letters (i+d)).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    rcases hx with a|a|a <;> rcases hy with b|b|b <;> norm_num [w,v,a,b]

theorem last_table (x y : C → ℤ)
    (letters : ∀ i, (x i = 0 ∧ (y i=1 ∨ y i= -1)) ∨
                     (y i = 0 ∧ (x i=1 ∨ x i= -1)))
    (sx : ∑ i, x i = 0) (wx : ∑ i, x i ^ 2 = 18)
    (wy : ∑ i, y i ^ 2 = 19)
    (skew : ∀ d, cross x y d = cross y x d) : False := by
  have z := parity x y letters (fun d => (reverse x y d).trans (skew d).symm)
  rw [sx,wx,wy] at z
  omega

theorem first_tables {x y s t : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (eq : (10*x+16*y+11*s+11*t=334 ∧ -3*s+3*t=0 ∧ 2*x+2*y-2*t=0) ∨
          (10*x+16*y+13*s+9*t=334 ∧ 4*s-4*t=0 ∧ 2*x+2*y+s-3*t=0) ∨
          (10*x+16*y+11*s+11*t=334 ∧ -s+t=0 ∧ 2*x+2*y+2*s-4*t=0)) : False := by
  have e : 16*x+19*y=167 := by rcases eq with h|h|h <;> linarith
  have sy : y = 13 + 16*(114-11*x-13*y) := by linarith
  omega

end
end Legendre.Trip.Four
