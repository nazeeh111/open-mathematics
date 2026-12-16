import Direct.Protocol
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Log

/-! Numerical bounds for the sampler and the short paths.
Express large powers symbolically. None of these estimates relies on
evaluating a truth table or a particular random seed. -/

namespace Direct.Numeric

open Count

set_option maxHeartbeats 1000000

theorem below_two (x : ℕ) : x < 2^x := Nat.lt_two_pow_self

theorem absorb {x y : ℕ} (h : x ≤ y) : 2^x ≤ 2^y :=
  Nat.pow_le_pow_right (by decide) h

theorem two_le_power {u : ℕ} (hu : 0 < u) : 2*u ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]; omega

theorem color_cost {N g u b H : ℕ} (hu : 1024 ≤ u) (pos : 0 < N)
    (r : b = 256*u) (form : H = 2^b) (total : g*H = 65536*N) :
    ColorCost N g (g*H) (2^(16*u)) (2^(8*u)) (32*N) := by
  have small : 65536*2^(8*u) ≤ H := by
    rw [form,show 65536 = (2:ℕ)^16 by decide,← pow_add]
    exact absorb (by omega)
  have few : 2^(8*u)*g ≤ N := by
    have := (Nat.mul_le_mul_left g small).trans_eq total
    linarith only [this]
  have succ : 2^(16*u)+1 ≤ 2^(16*u+1) := by
    rw [pow_succ]
    have := Nat.pow_pos (n := 16*u) (by decide : 0 < 2)
    omega
  unfold ColorCost
  have expand : 2 * 2^(8*u) = 2^(8*u+1) := by rw [pow_succ,mul_comm]
  rw [expand]
  calc
    _ ≤ 2^6 * ((2^(16*u+1))^N * (((2^(16*u+1))^(2^(8*u)))^g * 2^(g*H))) *
        (2^(8*u+1))^(32*N) := by gcongr; decide
    _ ≤ (2^(16*u))^(32*N) := by
      simp only [← pow_mul,← pow_add]
      apply absorb
      have lower := Nat.mul_le_mul_right N hu
      have cap := Nat.mul_le_mul_left (16*u+1) few
      linarith only [pos,total,lower,cap]

theorem table_cost {u H b p len : ℕ} (hu : 1024 ≤ u)
    (r : b = 256*u) (form : H = 2^b) (even : len = 2*p)
    (long : 8*H ≤ b*len) :
    TableCost H (2^H) len u (8*u) p := by
  have hp : 0 < p := by
    have hh : 0 < H := form.symm ▸ Nat.pow_pos (by decide : 0 < 2)
    by_contra! bad
    have : len = 0 := by omega
    rw [this,mul_zero] at long
    omega
  have bnd : 2*u ≤ 2^u := two_le_power (by omega)
  unfold TableCost
  calc
    _ ≤ 2^6 * ((2^H)^(8*u) * (2^len * ((2^b)^(2*u))^len)) * (2^u)^(8*u*p) := by
      rw [form]
      gcongr; decide
    _ ≤ H^(8*u*p) := by
      rw [form] at long ⊢
      simp only [← pow_mul,← pow_add]
      apply absorb
      rw [even,r] at long ⊢
      have up : 1024*p ≤ u*p := Nat.mul_le_mul_right p hu
      have up2 : 1024*(u*p) ≤ u*(u*p) := Nat.mul_le_mul_right _ hu
      linarith only [Nat.mul_le_mul_left u long,up,up2,hp]

theorem samples {N g H len u b p : ℕ} (hu : 1024 ≤ u) (pos : 0 < N)
    (r : b = 256*u) (form : H = 2^b) (total : g*H = 65536*N)
    (even : len = 2*p) (long : 8*H ≤ b*len) :
    Samples N g H len H 256 (32*N) u (8*u) (2^(16*u)) (2^(8*u)) p := by
  refine ⟨by omega,Nat.pow_pos (by decide),even,by omega,?_,
    color_cost hu pos r form total,table_cost hu r form even long⟩
  calc
    36*2^N ≤ 2^6*2^N := by gcongr; decide
    _ ≤ 2^(2*(32*N)) := by rw [← pow_add]; exact absorb (by omega)

theorem radius {b H N : ℕ} (hb : 0 < b) (form : H = 2^b) (upper : N ≤ H^33) :
    N * 256^(256*(34*b)) < 257^(256*(34*b)) := by
  have one : 2 * 256^256 ≤ (257:ℕ)^256 := by
    have p := nat_bernoulli 256 1 256
    -- Cancel the factor 256 before applying monotonicity.
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
    change (256*(2*256^256) : ℕ) ≤ 256*(256+1)^256
    rw [← mul_assoc]
    exact p
  have rise := Nat.pow_le_pow_left one (34*b)
  rw [mul_pow,← pow_mul,← pow_mul] at rise
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos (by decide))) rise
  apply lt_of_le_of_lt upper
  rw [form,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem power_room {b u H : ℕ} (hu : 1024 ≤ u) (r : b = 256*u) (form : H = 2^b) :
    2^20 * b ≤ 2^(32*u) ∧ 2^(32*u) ≤ H := by
  constructor
  · calc
      _ ≤ 2^20 * (256 * 2^u) := by rw [r]; gcongr; exact (below_two u).le
      _ ≤ _ := by
        rw [show (256:ℕ) = 2^8 by decide,← pow_add,← pow_add]
        exact absorb (by omega)
  rw [form]
  exact absorb (by omega)

theorem path_room {b u H A : ℕ} (hu : 1024 ≤ u) (r : b = 256*u)
    (form : H = 2^b) (ha : A ≤ 2*b) :
    (2^(16*u)+1)^3 * (3*(H*(16*A)*(256*(34*b)))) ≤ H^2 ∧
    (2^(16*u)+1)^3 ≤ H^2 := by
  have exp := (power_room hu r form).1
  have cap : 2^(16*u)+1 ≤ 2^(16*u+1) := by
    have := Nat.pow_pos (n := 16*u) (by decide : 0 < 2)
    rw [pow_succ]; omega
  have cost : 16*A ≤ 2^(32*u) := by omega
  have rate : 256*(34*b) ≤ 2^(32*u) := by omega
  constructor
  · calc
      _ ≤ (2^(16*u+1))^3 * (2^2*(H*2^(32*u)*2^(32*u))) := by gcongr; decide
      _ ≤ _ := by
        rw [form]
        simp only [← pow_mul,← pow_add]
        exact absorb (by omega)
  calc
    _ ≤ (2^(16*u+1))^3 := Nat.pow_le_pow_left cap _
    _ ≤ _ := by rw [form,← pow_mul,← pow_mul]; exact absorb (by omega)

theorem paths {N H len u b A : ℕ} (hu : 1024 ≤ u) (r : b = 256*u) (form : H = 2^b)
    (ha : A ≤ 2*b) (upper : N ≤ H^33) (long : 8*H ≤ b*len) :
    Paths N H len 256 (32*N) u (8*u) (2^(16*u)) (2^(8*u)) (N/128) N
      (256*(34*b)) (H^2) (H*(16*A)) := by
  have hh : 0 < H := form.symm ▸ Nat.pow_pos (by decide : 0 < 2)
  have enough : H ≤ 32*(u*len) := by rw [r] at long; linarith
  have room := path_room hu r form ha
  refine ⟨le_rfl,by omega,?_,radius (by omega) form upper,by omega,room.1,room.2⟩
  linarith only [Nat.mul_le_mul_left N enough]

end Direct.Numeric
