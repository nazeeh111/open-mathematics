import Direct.PairDraw
import Direct.RankScale

/-! A single-layer pointer schedule for growing-arity predicates.
All estimates are on the integers. The parity rank argument is also
used in a different, two-level construction in the manuscript. -/

open Direct.Parity Direct.Numeric
noncomputable section
namespace Direct.Constraints

set_option maxHeartbeats 1600000

variable {H h g len u A b J T l t c k N : ℕ}

theorem joint_room (hu : 1024 ≤ u) (r : b = 256*u) (form : H = 2^b)
    (width : 8*h = H) (hi : A ≤ 2*b) (size : l = H*(16*A))
    (path : t = 256*(34*b)) (centers : J = 2^(16*u)) (lists : T = 8*u) :
    amount J h l t (H^11) T + rounds J ≤ H^13 ∧ 2^(4*T) ≤ H^13 := by
  have pay := (power_room hu r form).1
  have ca : 16*A ≤ 2^(32*u) := by omega
  have ct : t ≤ 2^(32*u) := by omega
  have cr : rounds J ≤ 2^(32*u) := by
    rw [rounds,centers,Nat.log_pow (by decide)]
    omega
  have cl : l ≤ H*2^(32*u) := by rw [size]; exact Nat.mul_le_mul_left _ ca
  have cz : 2^(4*T) ≤ H^13 := by
    rw [form,← pow_mul]
    exact absorb (by omega)
  refine ⟨?_,cz⟩
  let f := 2^(13*b-2)
  have a1 : J*l*(l*t) ≤ f := by
    calc
      _ ≤ J*(H*2^(32*u))*(H*2^(32*u)*2^(32*u)) := by gcongr
      _ ≤ _ := by
        rw [form,centers]; simp only [← pow_add]
        exact absorb (by omega)
  have a2 : rounds J*((8*h)*(512*J))*(l*t) ≤ f := by
    rw [width]
    calc
      _ ≤ 2^(32*u)*(H*(512*J))*(H*2^(32*u)*2^(32*u)) := by gcongr
      _ ≤ _ := by
        rw [form,centers,show (512:ℕ) = 2^9 by decide]; simp only [← pow_add]
        exact absorb (by omega)
  have a3 : 2^(4*T)*H^11*(l*t) ≤ f := by
    calc
      _ ≤ 2^(4*T)*H^11*(H*2^(32*u)*2^(32*u)) := by gcongr
      _ ≤ _ := by
        rw [form,← pow_mul 2 b 11]; simp only [← pow_add]
        exact absorb (by omega)
  have a4 : rounds J ≤ f := cr.trans (absorb (by omega))
  have eq : 4*f = H^13 := by
    unfold f
    rw [form,show (4:ℕ) = 2^2 by decide,← pow_add,← pow_mul]
    congr 1
    omega
  unfold amount
  omega

theorem many_names (large : 65536 ≤ H) (groups : g ≤ H^35)
    (short : len ≤ H) (few : c ≤ H^128) :
    2 * ((g * 2^(len*H)+1)^(H^13) * (c+1)^(H^13)) ≤ 2^(8*H^15) := by
  have growth := large_pow large (by decide : (1:ℕ) < 2)
  rw [pow_one] at growth
  have block : g * 2^(len*H)+1 ≤ 2^(2*H^2) := by
    have power := Nat.mul_le_mul_right (2^(len*H)) (groups.trans (log_bound H 35))
    rw [← pow_add] at power
    apply (plus_bit power).trans
    apply absorb
    linarith only [Nat.mul_le_mul_right H short,growth,large]
  have clause : c+1 ≤ 2^(2*H^2) := by
    apply (plus_bit (few.trans (log_bound H 128))).trans
    apply absorb
    linarith only [growth,large]
  calc
    _ ≤ 2 * ((2^(2*H^2))^(H^13) * (2^(2*H^2))^(H^13)) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul 2 (2*H^2) (H^13),← pow_add,mul_comm 2,← pow_succ]
      apply absorb
      linarith only [large_pow large (by decide : (15:ℕ) < 16),
        Nat.pow_pos (n := 15) (by omega : 0 < H)]

theorem layer_space (large : 65536 ≤ H) (size : k = 2^25*H^32) :
    k*H * (8*H^15) + k*H*(k*H) + 1 ≤ (2^(k+1))^2 := by
  have hp : 0 < H := by omega
  have hk : H^32 ≤ k := by rw [size]; exact Nat.le_mul_of_pos_left _ (by decide)
  have top : k*H ≤ H^35 := by
    have t : 2^25 ≤ H^2 :=
      (show 2^25 ≤ (65536:ℕ)^2 by decide).trans (Nat.pow_le_pow_left large 2)
    rw [size]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t)).trans_eq (by ring)
  have small : 8*H^15 ≤ H^35 := by
    have t := large_pow large (by decide : (15:ℕ) < 35)
    omega
  have one : k*H * (8*H^15) ≤ 2^(H*70) := by
    apply LE.le.trans _ (log_bound H 70)
    simpa only [← pow_add] using Nat.mul_le_mul top small
  have two : k*H * (k*H) ≤ 2^(H*70) := by
    apply LE.le.trans _ (log_bound H 70)
    simpa only [← pow_add] using Nat.mul_le_mul top top
  have big := large_pow large (by decide : (1:ℕ) < 32)
  rw [pow_one] at big
  rw [← pow_mul]
  apply LE.le.trans _ (absorb (by omega : H*70+2 ≤ (k+1)*2))
  rw [pow_succ _ (H*70+1),pow_succ _ (H*70)]
  have := Nat.pow_pos (n := H*70) (by decide : 0 < 2)
  omega

theorem layer_capacity (large : 65536 ≤ H) (short : len ≤ H) :
    H^13*(len*H)*(8*H^15+H^17) ≤ 2*H^32 := by
  have bound : 8*H^15 ≤ H^17 := by
    have t := large_pow large (by decide : (15:ℕ) < 17)
    omega
  calc
    _ ≤ H^13*(H*H)*(H^17+H^17) := by gcongr
    _ = _ := by ring

theorem layer_precision (large : 65536 ≤ H) (size : k = 2^25*H^32) :
    4 * 2^(2*H^32) < (2^(k+1))^2 := by
  have pos := Nat.pow_pos (n := 32) (by omega : 0 < H)
  rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem layer_trees {p : ℕ} (large : 65536 ≤ H)
    (rel : k = p*H^16) :
    2*(2^k*(2^(8*H^15)*(1+2*H^32))^p) ≤ (2^(k+1))^2 := by
  have high := large_pow large (by decide : (1:ℕ) < 15)
  rw [pow_one] at high
  have price : 1+2*H^32 ≤ 2^(8*H^15) := by
    have bound := Nat.mul_le_mul_left 2 (log_bound H 32)
    rw [mul_comm 2 (2^(H*32)),← pow_succ] at bound
    rw [add_comm]
    exact (plus_bit bound).trans (absorb (by omega))
  have total : (8*H^15+8*H^15)*p ≤ k := by
    rw [rel]
    linarith only [Nat.mul_le_mul_right p (large_pow large (by decide : (15:ℕ) < 16)),
      Nat.zero_le (p*H^15)]
  calc
    _ ≤ 2*(2^k * (2^(8*H^15)*2^(8*H^15))^p) := by gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_mul,← pow_add,mul_comm,← pow_succ,← pow_mul]
      exact absorb (by omega)

end Direct.Constraints
