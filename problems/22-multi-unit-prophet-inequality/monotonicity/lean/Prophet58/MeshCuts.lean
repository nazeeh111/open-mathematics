import Prophet58.MeshOrbit

/-! Backwards coordinates for the finite one-choice partition. -/

namespace Prophet58.Mesh
noncomputable section
open Real

structure Cuts (m : ℕ) (a : ℝ) where
  y : ℕ → ℝ
  left : y 0 = 0
  right : y (m+2) = 1
  ordered : Monotone y
  next : ∀ i ≤ m+1, ((m:ℝ)+1)*(y (i+1))^(m+2) = ((m:ℝ)+2)*(y i)^(m+1)+a

variable {n m i : ℕ} {a : ℝ}

theorem Boundary.orbit_anti (B : Boundary n a) (i : ℕ) (hi : i ≤ n) :
    0 ≤ orbit a (size n) i ∧ (i < n → orbit a (size n) (i+1) < orbit a (size n) i) := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨B.zero.ge,by omega⟩
  | of_succ i hi ih =>
    have e := update_bound (size_pos B.hn).le (size_lt B.hn)
      (orbit_le B.positive.le (size_pos B.hn).le (size_lt B.hn) i) a
    rw [← orbit] at e
    have g := e.trans_lt (sub_lt_self _ (mul_pos (size_pos B.hn) B.positive))
    have p := ih.1.trans_lt g
    have v : 0 < orbit a (size n) i :=
      (lt_max_iff.mp p).resolve_left (lt_irrefl _)
    rw [max_eq_right v.le] at g
    exact ⟨v.le,fun _ => g⟩

def reverseEntry (n : ℕ) (a : ℝ) (i : ℕ) := orbit a (size n) (n-i)

theorem reverse_nonneg (B : Boundary n a) (i : ℕ) :
    0 ≤ reverseEntry n a i := (B.orbit_anti _ (Nat.sub_le n i)).1

theorem reverse_mono (B : Boundary n a) : Monotone (reverseEntry n a) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold reverseEntry
  rcases lt_or_ge i n with h|h
  · rw [show n-i=n-(i+1)+1 by omega]
    exact ((B.orbit_anti _ (by omega : n-(i+1) ≤ n)).2 (by omega)).le
  · rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega : n ≤ i+1)]

def knot (m : ℕ) (a : ℝ) (i : ℕ) := (reverseEntry (m+2) a i) ^ ((↑(m+1:ℕ):ℝ)⁻¹)

theorem knot_power (B : Boundary (m+2) a) (i : ℕ) :
    (knot m a i)^(m+1)=reverseEntry (m+2) a i :=
  Real.rpow_inv_natCast_pow (reverse_nonneg B _) (by omega)

theorem knot_shift (B : Boundary (m+2) a) (i : ℕ) :
    (knot m a i)^(m+2)=
      (reverseEntry (m+2) a i) ^ (1/(1-size (m+2))) := by
  rw [knot,← Real.rpow_mul_natCast (reverse_nonneg B _)]
  congr 1
  unfold size
  push_cast
  have p : (m:ℝ)+2-1≠0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have q : 1-1/((m:ℝ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,size] using (sub_pos.mpr (size_lt (by omega : 2 ≤ m+2))).ne'
  rw [show 1-1/((m:ℝ)+2)=(m+1)/((m:ℝ)+2) by field_simp;ring]
  rw [one_div,inv_div,div_eq_mul_inv,mul_comm]

theorem knots (B : Boundary (m+2) a) : Nonempty (Cuts m a) := by
  have u : (↑(m+1:ℕ):ℝ)⁻¹ ≠ 0 := by positivity
  refine ⟨⟨knot m a,?_,?_,?_,?_⟩⟩
  · rw [knot,reverseEntry,Nat.sub_zero,B.zero,Real.zero_rpow u]
  · rw [knot,reverseEntry,tsub_self,orbit,one_rpow]
  · intro i j hij
    exact Real.rpow_le_rpow (reverse_nonneg B _) (reverse_mono B hij) (by positivity)
  · intro i hi
    rw [knot_power B,knot_shift B]
    have h : reverseEntry (m+2) a i =
        update a (size (m+2)) (reverseEntry (m+2) a (i+1)) := by
      rw [reverseEntry,reverseEntry,show m+2-i=m+2-(i+1)+1 by omega,orbit]
    rw [h,update_at (reverse_nonneg B _),step,size]
    push_cast
    field_simp
    ring_nf
    simp

end
end Prophet58.Mesh
