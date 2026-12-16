import Direct.Costs

/-! A concrete finite schedule. H is the order of the evaluation field,
the block size, and the alphabet size. Cluster capacity H^7 suffices. -/

namespace Direct.Numeric

set_option maxHeartbeats 1500000

variable {H g len k p c N r b A : ℕ}

theorem plus_bit {x y : ℕ} (h : x ≤ 2^y) : x+1 ≤ 2^(y+1) := by
  have := Nat.pow_pos (n := y) (by decide : 0 < 2)
  rw [pow_succ]
  omega

theorem log_bound (H n : ℕ) : H^n ≤ 2^(H*n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (below_two _).le _

theorem large_pow (h : 65536 ≤ H) {i j : ℕ} (le : i < j) : 65536 * H^i ≤ H^j := by
  have : 0 < H := by omega
  exact calc
    _ ≤ H * H^i := Nat.mul_le_mul_right _ h
    _ = H^(i+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right this le

theorem labels (h : 65536 ≤ H) (groups : g ≤ H^33) (short : len ≤ H)
    (clauses : c ≤ H^128) :
    2 * ((g * 2^(len*H)+1)^(H^2) * (c+1)^(H^2)) ≤ 2^(H^5) := by
  have growth := large_pow h (by decide : (1:ℕ) < 2)
  rw [pow_one] at growth
  have block : g * 2^(len*H)+1 ≤ 2^(2*H^2) := by
    have power := Nat.mul_le_mul_right (2^(len*H)) (groups.trans (log_bound H 33))
    rw [← pow_add] at power
    apply (plus_bit power).trans
    apply absorb
    linarith only [Nat.mul_le_mul_right H short,growth,h]
  have clause : c+1 ≤ 2^(2*H^2) := by
    apply (plus_bit (clauses.trans (log_bound H 128))).trans
    apply absorb
    linarith only [growth,h]
  calc
    _ ≤ 2 * ((2^(2*H^2))^(H^2) * (2^(2*H^2))^(H^2)) := by gcongr
    _ ≤ 2^(H^5) := by
      rw [show (2:ℕ) * ((2^(2*H^2))^(H^2) * (2^(2*H^2))^(H^2)) =
        2^((2*H^2)*(H^2)+(2*H^2)*(H^2)+1) by rw [← pow_mul 2 (2*H^2) (H^2),← pow_add,mul_comm 2,← pow_succ]]
      apply absorb
      linarith only [large_pow h (by decide : (4:ℕ) < 5),
        Nat.pow_pos (n := 4) (by omega : 0 < H)]

theorem space (h : 65536 ≤ H) (size : k = 2^24*H^32) :
    k*H * H^5 + k*H*(k*H) + 1 ≤ 2^(2*k+1) := by
  have hp : 0 < H := by omega
  have hk : H^32 ≤ k := by rw [size]; exact Nat.le_mul_of_pos_left _ (by decide)
  have top : k*H ≤ H^35 := by
    have t : 2^24 ≤ H^2 := by
      exact (show 2^24 ≤ (65536:ℕ)^2 by decide).trans (Nat.pow_le_pow_left h 2)
    rw [size]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t)).trans_eq (by ring)
  have small : H^5 ≤ H^35 := Nat.pow_le_pow_right hp (by decide)
  have one : k*H * H^5 ≤ 2^(H*70) := by
    apply LE.le.trans _ (log_bound H 70)
    simpa only [← pow_add] using Nat.mul_le_mul top small
  have two : k*H * (k*H) ≤ 2^(H*70) := by
    apply LE.le.trans _ (log_bound H 70)
    simpa only [← pow_add] using Nat.mul_le_mul top top
  have big := large_pow h (by decide : (1:ℕ) < 32)
  rw [pow_one] at big
  apply LE.le.trans _ (absorb (by omega : H*70+2 ≤ 2*k+1))
  rw [pow_succ _ (H*70+1),pow_succ _ (H*70)]
  have := Nat.pow_pos (n := H*70) (by decide : 0 < 2)
  omega

theorem term_width (h : 65536 ≤ H) (short : len ≤ H) :
    H^2 * (len*H) * (H^5+H^7) ≤ 2*H^11 := by
  have bound := Nat.pow_le_pow_right (by omega : 0 < H) (by decide : (5:ℕ) ≤ 7)
  calc
    _ ≤ H^2 * (H*H) * (H^7+H^7) := by gcongr
    _ = _ := by ring

theorem verification_budget (h : 65536 ≤ H)
    (rel : k = p*H^6) :
    2 * (2^k * (2^(H^5)*(1+2*H^11))^p) ≤ 2^(2*k+1) := by
  have high := large_pow h (by decide : (1:ℕ) < 5)
  rw [pow_one] at high
  have price : 1+2*H^11 ≤ 2^(H^5) := by
    have bound := Nat.mul_le_mul_left 2 (log_bound H 11)
    rw [mul_comm 2 (2^(H*11)),← pow_succ] at bound
    rw [add_comm]
    exact (plus_bit bound).trans (absorb (by omega))
  have factor : (H^5+H^5)*p ≤ k := by
    rw [rel]
    linarith only [Nat.mul_le_mul_right p (large_pow h (by decide : (5:ℕ) < 6)),
      Nat.zero_le (p*H^5)]
  calc
    _ ≤ 2 * (2^k * (2^(H^5)*2^(H^5))^p) := by gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_mul,← pow_add,mul_comm,← pow_succ]
      exact absorb (by omega)

theorem accuracy (h : 65536 ≤ H) (size : k = 2^24*H^32) :
    4 * 2^(2*H^11) < 2^(2*k+1) := by
  have enough : H^32 ≤ k := by rw [size]; exact Nat.le_mul_of_pos_left _ (by decide)
  have pay := large_pow h (by decide : (11:ℕ) < 32)
  have := Nat.pow_pos (n := 11) (by omega : 0 < H)
  rw [show (4:ℕ) = 2^2 by decide,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem clock (h : 0 < H) (long : 2^24*(r+1) ≤ A) :
    4 * (2^(2*(2^24*H^32)+1))^r ≤ 2^(16*A*H^32) := by
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add]
  apply absorb
  have pos := Nat.pow_pos (n := 32) h
  linarith only [Nat.mul_le_mul_right (H^32) long, Nat.mul_le_mul_left r pos, pos, Nat.zero_le r]

def config (u H A L : ℕ) : Parameters :=
  { N := 16*A*H^32, g := 65536*(16*A)*H^31, H := H, len := 16*L,
    a := 256, h := 32*(16*A*H^32), u := u, T := 8*u,
    j := 2^(16*u), Q := 2^(8*u), half := 8*L,
    e := (16*A*H^32)/128, K := 16*A*H^32, t := 256*(34*(256*u)),
    z := H^2, l := H*(16*A), p := 2^24*H^26, D := H^7, b := H^5,
    W := 2*H^11, n := 2^(2*(2^24*H^32)+1) }

theorem margins {u L : ℕ} (hu : 1024 ≤ u) (form : H = 2^(256*u))
    (lo : 256*u ≤ A) (hi : A ≤ 2*(256*u)) (div : A*L = H)
    (clauses : c ≤ H^128) : (config u H A L).Margins c := by
  have large : 65536 ≤ H := by
    rw [form,show (65536:ℕ) = 2^16 by decide]; exact absorb (by omega)
  have hp : 0 < H := by omega
  have ap : 0 < A := by omega
  have positive : 0 < 16*A*H^32 := Nat.mul_pos (Nat.mul_pos (by decide) ap) (Nat.pow_pos hp)
  have guard : 16*A ≤ H := by
    have := power_room hu rfl form
    omega
  have nbound : 16*A*H^32 ≤ H^33 := by
    exact (Nat.mul_le_mul_right (H^32) guard).trans_eq (by ring)
  have total : 65536*(16*A)*H^31*H = 65536*(16*A*H^32) := by ring
  have groups : 65536*(16*A)*H^31 ≤ H^33 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [total]
    exact (Nat.mul_le_mul large nbound).trans_eq (mul_comm _ _)
  have short : 16*L ≤ H := (Nat.mul_le_mul_right L (by omega : 16 ≤ A)).trans_eq div
  have long : 8*H ≤ 256*u*(16*L) := by
    linarith only [div,Nat.mul_le_mul_right L hi]
  have count : 65536*(16*A)*H^31*(16*L) = 2^24*H^32 := by
    calc
      _ = 2^24*H^31*(A*L) := by ring
      _ = _ := by rw [div]; ring
  have shift : 65536*(16*A)*H^31*(16*L*H) = 2^24*H^32*H := by
    rw [← mul_assoc,count]
  refine ⟨positive,hp,samples hu positive rfl form total (by change 16*L = 2*(8*L); ring) long,
    paths hu rfl form hi nbound long,?_,?_,?_,?_,?_,?_⟩
  · simp only [Parameters.rowBound,config,shift]
    exact le_of_eq (by ring)
  · exact labels large groups short clauses
  · simp only [Parameters.rowBound,config,shift]
    exact space large rfl
  · exact term_width large short
  · exact accuracy large rfl
  simp only [config,count]
  exact verification_budget large (by ring)

end Direct.Numeric
