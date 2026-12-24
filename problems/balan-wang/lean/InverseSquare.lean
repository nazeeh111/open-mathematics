import TransferBound

/-!
Unrestricted critical-count inverse-square bound. Here t denotes a
*squared* lower bound. For the constant 160000 the theorem gives
sqrt(t) ≤ 160000 / m^2. We allow general real arrays, including
ones with a singular square block.
-/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}

theorem Stable.master (h : Stable a t) {k : ℕ} (hk : k+2 = m) {N : ℝ}
    (hN : N = ↑(n-k)) (hn : 40 ≤ N) :
    t * N^3 * ((m : ℝ)-1)^2 ≤ 3200000000 * ∑ i, sq (a i) := by
  have hm : 0 < mass a (k+1) := h.mass_pos (by omega)
  have hp : 0 ≤ ∑ i, sq (a i) := sum_nonneg (fun i _ => sq_ge _)
  have hb := h.global_energy hk hN hn
  have ht := mul_le_mul_of_nonneg_left hb h.pos.le
  have hx : t * (N^3 * mass a k) ≤ 1600000000 * mass a (k+1) := by
    refine ht.trans (le_of_eq ?_)
    rw [← mul_assoc, mul_comm (1600000000:ℝ),← mul_assoc t,mul_inv_cancel₀ h.pos.ne']
    ring
  have b := mul_le_mul_of_nonneg_left (h.ratio hk)
    (mul_nonneg h.pos.le (pow_nonneg (show 0 ≤ N by linarith) 3))
  have c := mul_le_mul_of_nonneg_right hx hp
  apply le_of_mul_le_mul_right _ hm
  linarith only [b,c]

theorem Stable.basic (h : Stable a t) (hm : 2 ≤ m)
    (ha : ∀ i, sq (a i) ≤ 1) : t ≤ (m : ℝ) := by
  obtain ⟨B,_,hb⟩ := h.extend (S := ∅) (by simp)
  let j : Fin m := ⟨0,by omega⟩
  have hz : sq (axis j) = 1 := by rw [sq,axis_ip]; simp [axis]
  have b := h.bound B hb (axis j)
  rw [hz,mul_one] at b
  refine b.trans ?_
  calc
    _ ≤ ∑ _i ∈ B, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      have he := ip_sq (a i) (axis j)
      rw [hz,mul_one] at he
      exact he.trans (ha i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,hb,mul_one]

theorem Stable.critical (h : Stable a t) (hm : 2 ≤ m) (hn : n+1 = 2*m)
    (ha : ∀ i, sq (a i) ≤ 1) : t * (m : ℝ)^4 ≤ 160000^2 := by
  have hr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hz : (0:ℝ) < m := by linarith
  by_cases sm : m < 40
  · have hs : (m:ℝ) ≤ 40 := by exact_mod_cast sm.le
    calc
      _ ≤ (m : ℝ) * (m : ℝ)^4 := mul_le_mul_of_nonneg_right (h.basic hm ha) (pow_nonneg hz.le _)
      _ = (m : ℝ)^5 := by ring
      _ ≤ (40:ℝ)^5 := pow_le_pow_left₀ hz.le hs _
      _ ≤ _ := by norm_num
  let k := m-2
  have hk : k+2 = m := by unfold k; omega
  have he : n-k = m+1 := by omega
  have e : (m:ℝ)+1 = ↑(n-k) := by rw [he,Nat.cast_add,Nat.cast_one]
  have hl : (40:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 40 ≤ m+1 by omega)
  have b := h.master hk e hl
  have tr : (∑ i, sq (a i)) ≤ 2*(m:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := sum_le_sum (fun i _ => ha i)
      _ = (n:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (show n ≤ 2*m by omega)
  have hs : (m:ℝ)^3 ≤ ((m:ℝ)+1)^3 := pow_le_pow_left₀ hz.le (by linarith) _
  have ht : ((m:ℝ)/2)^2 ≤ ((m:ℝ)-1)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left hs h.pos.le) ht (sq_nonneg _)
    (mul_nonneg h.pos.le (pow_nonneg (by linarith) _))
  apply le_of_mul_le_mul_right _ hz
  linarith only [hc,b,tr]

/-- All square row restrictions and all real row-bounded matrices. -/
theorem inverse_square (a : ArrayR n m) (hm : 2 ≤ m) (hn : n+1 = 2*m)
    (rows : ∀ i, ∑ j, (a i j)^2 ≤ 1)
    (lower : ∀ S : Sites n, S.card = m → ∀ x : Vec m,
      t * (∑ j, x j ^ 2) ≤ ∑ i ∈ S, (∑ j, a i j * x j) ^ 2) :
    t * (m : ℝ)^4 ≤ 160000^2 := by
  by_cases ht : 0 < t
  · have h : Stable a t := ⟨by omega,ht,by simpa only [Bound,sq_sum,ip] using lower⟩
    exact h.critical hm hn (by simpa only [sq_sum] using rows)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht)
      (by rw [show (4:ℕ) = 2*2 from rfl,pow_mul]; exact sq_nonneg _)).trans (sq_nonneg _)

/-- The same upper bound directly for squared amplitude stability modulo sign. -/
theorem inverse_square_amplitude (a : ArrayR n m) (hm : 2 ≤ m) (hn : n+1 = 2*m)
    (rows : ∀ i, ∑ j, (a i j)^2 ≤ 1) (ht : 0 ≤ t)
    (lower : ∀ x y : Vec m, t * min (sqSize (x - y)) (sqSize (x + y)) ≤
      ∑ i, (|ip (a i) x| - |ip (a i) y|)^2) :
    t * (m : ℝ)^4 ≤ 160000^2 :=
  inverse_square a hm hn rows ((amplitude_iff (fun i => row (a i)) hn t ht).mp lower)

end CriticalFrames.Geometry
end

#print axioms CriticalFrames.Geometry.Stable.master
#print axioms CriticalFrames.Geometry.inverse_square
#print axioms CriticalFrames.Geometry.inverse_square_amplitude
