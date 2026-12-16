import Direct.PairSizes

/-! Instantiate the test budget, sampling constraints and pointer
schedule together at all sufficiently large message lengths. -/

open Direct.Coding Direct.Parity Direct.Numeric
noncomputable section
namespace Direct.Constraints

set_option maxHeartbeats 1800000

variable {m r h g c : ℕ} (s : Setup m r)

def paired (h g : ℕ) : Plan :=
  { N := s.par.N, g := g, h := h, len := s.par.len, u := s.u, T := s.par.T,
    J := s.par.j, t := s.par.t, l := s.par.l, a := s.H^11, z := s.H^13,
    p := 2^25*s.H^16, D := s.H^17, b := 8*s.H^15, W := 2*s.H^32, n := s.par.n^2 }

theorem halves : ∃ h g, 8*h = s.H ∧ 2*g = s.par.g := by
  refine ⟨2^(256*s.u-3),32768*(16*s.A)*s.H^31,?_,?_⟩
  · have := s.big
    rw [s.logH,show (8:ℕ) = 2^3 by decide,← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ 256*s.u)]
  change _ = 65536*(16*s.A)*s.H^31
  ring

theorem cover_count (parts : 2*g = s.par.g) : (2*g+2*g)*s.par.len = 2^25*s.H^32 := by
  rw [parts]
  change (65536*(16*s.A)*s.H^31+65536*(16*s.A)*s.H^31)*(16*s.L) = _
  calc
    _ = 2^25*s.H^31*(s.A*s.L) := by ring
    _ = _ := by rw [s.div]; ring

theorem system (width : 8*h = s.H) (parts : 2*g = s.par.g) (few : c ≤ s.H^128) :
    (paired s h g).Bounds c := by
  have hu := s.big
  have lo := s.lo
  have hi := s.hi
  have large : 65536 ≤ s.H := by
    rw [s.logH,show (65536:ℕ) = 2^16 by decide]
    exact absorb (by omega)
  have hp : 0 < s.H := by omega
  have hx : s.H ≤ s.par.N := by
    refine le_trans ?_ s.axis
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : (1:ℕ) ≤ 32)
  have count := cover_count s parts
  have k : (paired s h g).k = 2^25*s.H^32 := count
  have power : s.par.n = 2^(2^25*s.H^32+1) := by
    change 2^(2*(2^24*s.H^32)+1) = _
    congr 1
    ring
  have total : 2*g*s.H = 65536*s.par.N := by
    rw [parts]
    change 65536*(16*s.A)*s.H^31*s.H = 65536*(16*s.A*s.H^32)
    ring
  have big : 4 ≤ g := by
    have pos := Nat.pow_pos (n := 31) hp
    change 2*g = 65536*(16*s.A)*s.H^31 at parts
    have step := Nat.mul_le_mul_left (65536*(16*s.A)) (show 1 ≤ s.H^31 from pos)
    omega
  have n : s.par.N ≤ s.H^33 := by
    have cost := power_room hu rfl s.logH
    have rate : 16*s.A ≤ s.H := by omega
    change 16*s.A*s.H^32 ≤ _
    exact (Nat.mul_le_mul_right _ rate).trans_eq (by ring)
  have groups : 2*g+2*g ≤ s.H^35 := by
    have pay := large_pow large (by decide : (33:ℕ) < 34)
    have first : 2*g ≤ s.H^34 :=
      (Nat.le_mul_of_pos_right _ hp).trans (total.le.trans ((Nat.mul_le_mul_left _ n).trans pay))
    have pay2 := large_pow large (by decide : (34:ℕ) < 35)
    omega
  have short : s.par.len ≤ s.H := (Nat.mul_le_mul_right s.L (by omega : 16 ≤ s.A)).trans_eq s.div
  have mod := s.cal.all 0 (Nat.zero_le _)
  have room := joint_room hu rfl s.logH width hi
    (show s.par.l = s.H*(16*s.A) from rfl) (show s.par.t = 256*(34*(256*s.u)) from rfl)
    (show s.par.j = 2^(16*s.u) from rfl) (show s.par.T = 8*s.u from rfl)
  refine ⟨show 5 ≤ s.par.N by omega,big,show 8 ≤ h by omega,?_,?_,?_,?_,?_,?_,
    room.1,room.2,?_,?_,?_,?_,?_,?_⟩
  · change 2^(16*s.u) ≤ h
    have cost : 8*2^(16*s.u) ≤ s.H := by
      rw [show (8:ℕ) = 2^3 by decide,← pow_add,s.logH]
      exact absorb (by omega)
    omega
  · change 8*s.par.N ≤ h*g
    rw [← width] at total
    linarith only [total,Nat.zero_le s.par.N]
  · change 0 < s.H*(16*s.A)
    exact Nat.mul_pos hp (by omega)
  · have long : s.H ≤ 32*(s.u*s.par.len) := by
      change s.H ≤ 32*(s.u*(16*s.L))
      linarith only [s.div,Nat.mul_le_mul_right s.L hi]
    change s.par.N ≤ g*(s.u*s.par.len)
    linarith only [total,Nat.mul_le_mul_left g long,Nat.zero_le s.par.N]
  · change Count.Samples s.par.N (2*g) (8*h) s.par.len (8*h) 256 (32*s.par.N)
      s.u s.par.T s.par.j (2^s.par.T) (s.par.len/2)
    rw [width,parts,show s.par.len/2 = s.par.half by
      change 16*s.L/2 = 8*s.L
      omega]
    exact mod.sample
  · change Count.Paths s.par.N (8*h) s.par.len 256 (32*s.par.N) s.u s.par.T s.par.j
      (2^s.par.T) (s.par.N/128) s.par.N s.par.t ((8*h)^2) s.par.l
    rw [width]
    exact mod.paths
  · change (2*g+2*g)*(s.par.len*(8*h)) ≤ 2^25*s.H^16*s.H^17
    rw [width,← mul_assoc,count]
    exact le_of_eq (by ring)
  · change 2*(((2*g+2*g)*2^(s.par.len*(8*h))+1)^(s.H^13)*(c+1)^(s.H^13)) ≤ 2^(8*s.H^15)
    rw [width]
    exact many_names large groups short few
  · let size := (2*g+2*g)*(s.par.len*(8*h))
    have shift : size = 2^25*s.H^32*s.H := by
      unfold size
      rw [width,← mul_assoc,count]
    change size*(8*s.H^15) + size*size + 1 ≤ s.par.n^2
    rw [shift,power]
    exact layer_space large rfl
  · change s.H^13*(s.par.len*(8*h))*(8*s.H^15+s.H^17) ≤ 2*s.H^32
    rw [width]
    exact layer_capacity large short
  · change 4*2^(2*s.H^32) < s.par.n^2
    rw [power]
    exact layer_precision large rfl
  · change 2*(2^(paired s h g).k*(2^(8*s.H^15)*(1+2*s.H^32))^(2^25*s.H^16)) ≤ s.par.n^2
    rw [k,power]
    exact layer_trees large (by ring)

end Direct.Constraints
