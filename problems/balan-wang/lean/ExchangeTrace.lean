import Exchanges

/-! A Frobenius bound on every square inverse from one exterior row. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n}

/-- Separate the component parallel to the exterior coefficient vector. -/
private lemma centered_sum (S : Sites n) (c : Fin n → ℝ) (b : Fin n → Vec m)
    (z : Vec m) (T : ℝ) (hz : (∑ i ∈ S, c i • b i) = z)
    (hT : (∑ i ∈ S, c i ^ 2) = T) :
    (∑ i ∈ S, sq (T • b i - c i • z)) =
    T^2 * (∑ i ∈ S, sq (b i)) - T * sq z := by
  have hd : (∑ i ∈ S, c i * ip (b i) z) = sq z := by
    have h := congrArg (fun w => ip w z) hz
    simpa only [sum_ip, smul_ip, sq] using h
  have he (i) : sq (T • b i - c i • z) =
      T^2 * sq (b i) - 2*T * (c i * ip (b i) z) + c i^2 * sq z := by
    simp only [sq, sub_ip, ip_sub, smul_ip, ip_smul, ip_comm z (b i)]
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hd, hT]
  ring

/-- The sum of squared dual lengths times the common squared lower bound
is at most two minus the reciprocal dimension. -/
theorem Stable.exchange_trace (h : Stable a t) (hm : 0 < m) (hn : m < n)
    (hs : S.card = m) :
    (m : ℝ) * t * (∑ i ∈ S, sq (dual a S i)) ≤ 2*m - 1 := by
  obtain ⟨j,_,hj⟩ := exists_mem_not_mem_of_card_lt_card
    (show S.card < (univ : Sites n).card by simpa [hs] using hn)
  let b := dual a S
  let c (i : Fin n) := ip (a j) (b i)
  let T := ∑ i ∈ S, c i ^ 2
  let z := ∑ i ∈ S, c i • b i
  have ht : 0 < T := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have nz : c i ≠ 0 := h.exchange_coord hs hi (fun e => hj (mem_of_mem_erase e))
    exact sum_pos' (fun k _ => sq_nonneg _) ⟨i,hi,sq_pos_of_ne_zero nz⟩
  have hz (k) (hk : k ∈ S) : ip (a k) z = c k := h.eval_sum hs.le hk c
  have hb : t * sq z ≤ T := by
    refine (h.bound S hs z).trans (le_of_eq (sum_congr rfl ?_))
    intro k hk
    rw [hz k hk]
  have hjz : ip (a j) z = T := by
    unfold z T
    rw [ip_sum]
    exact sum_congr rfl fun k _ => by rw [ip_smul, pow_two]
  have hi (i : Fin n) (hmem : i ∈ S) :
      t * sq (T • b i - c i • z) ≤ c i ^ 2 * T - (c i ^ 2)^2 := by
    have hn' : j ∉ S.erase i := fun e => hj (mem_of_mem_erase e)
    have hc : (insert j (S.erase i)).card = m := by
      rw [card_insert_of_not_mem hn',card_erase_add_one hmem,hs]
    refine (h.bound _ hc _).trans (le_of_eq ?_)
    rw [sum_insert hn', ip_sub, ip_smul, ip_smul, hjz]
    have eq : T * ip (a j) (b i) - c i * T = 0 := sub_eq_zero.mpr (mul_comm _ _)
    rw [eq, zero_pow (by decide : 2 ≠ 0), zero_add]
    calc
      _ = ∑ k ∈ S.erase i, c i ^ 2 * c k ^ 2 := by
        refine sum_congr rfl ?_
        intro k hk
        obtain ⟨hne,hk'⟩ := mem_erase.mp hk
        have he : ip (a k) (b i) = 0 := by
          rw [show b = dual a S from rfl, h.dual_ip hs.le hk' hmem, if_neg hne.symm]
        rw [ip_sub, ip_smul, ip_smul, he, hz k hk']
        ring
      _ = _ := by
        rw [← mul_sum, show T = ∑ k ∈ S, c k ^ 2 from rfl,
            ← add_sum_erase S (fun k => c k ^ 2) hmem]
        ring
  have ha := sum_le_sum hi
  rw [← mul_sum, centered_sum S c b z T rfl rfl, sum_sub_distrib, ← sum_mul] at ha
  change t * (T ^ 2 * (∑ i ∈ S, sq (b i)) - T * sq z) ≤
        T * T - (∑ i ∈ S, (c i ^ 2) ^ 2) at ha
  have cs : T^2 ≤ (m : ℝ) * (∑ i ∈ S, (c i ^ 2) ^ 2) := by
    have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => c i ^ 2)
    simpa [hs,T] using hcs
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  change T^2 * (m * t * (∑ i ∈ S, sq (b i))) ≤ T^2 * (2*m-1)
  linarith only [mul_le_mul_of_nonneg_left ha mp.le, cs,
    mul_le_mul_of_nonneg_left hb (mul_pos mp ht).le]

#print axioms CriticalFrames.Geometry.Stable.exchange_trace
end CriticalFrames.Geometry
end
