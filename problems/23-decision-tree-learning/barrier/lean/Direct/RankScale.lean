import Direct.TensorRepair

/-! Record the integer choices of the earlier calibration, in particular
the locality and code length that are passed to the parity sampler. -/

open Finset Direct.Coding Direct.Numeric
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

structure Setup (m r : ℕ) where
  u : ℕ
  H : ℕ
  A : ℕ
  L : ℕ
  v : ℕ
  big : 1024 ≤ u
  logH : H = 2^(256*u)
  lo : 256*u ≤ A
  hi : A ≤ 2*(256*u)
  div : A*L = H
  near : (256*u)*H^32 ≤ constantFactor*m
  cal : Scale m r (config u H A L) v (256*u) A

variable {m r : ℕ}

set_option maxHeartbeats 1600000 in
theorem setup (big : cutoff r ≤ m) : Nonempty (Setup m r) := by
  obtain ⟨u,strong,fit,upper⟩ := choose_u big
  unfold base at strong
  have hu : 1024 ≤ u := by omega
  let b := 256*u
  have hb : 7 ≤ b := by unfold b; omega
  let H := 2^b
  obtain ⟨j,L,lo,hi,div⟩ := round_inner (show 2 ≤ b by omega)
  let A := 2^j
  let s := config u H A L
  refine ⟨u,H,A,L,4+j+b*32,hu,rfl,lo,hi,div,upper,?_⟩
  refine ⟨hb,?_,rfl,⟨_,rfl⟩,time_bound fit upper,
    schedule_sizes hu rfl lo hi div fit,fit,rfl,?_,
    Nat.mul_div_le _ _,le_rfl,?_,fun c hc => margins hu rfl lo hi div (clause_bound hu fit hc)⟩
  · change 16*2^j*(2^b)^32 = 2^(4+j+b*32)
    rw [pow_add 2 (4+j),pow_add 2 4,pow_mul 2 b 32]
    rfl
  · change b < 2*2^j
    omega
  apply large_clock (b := b) (by unfold b; omega) (H := H) rfl lo
  change 2^24*(r+1) ≤ 2^j
  unfold b at lo
  omega

namespace Setup
variable (s : Setup m r)
abbrev par := config s.u s.H s.A s.L

theorem positive : 0 < s.par.N := by
  rw [show s.par.N = 2^s.v from s.cal.points]
  positivity

theorem length : s.par.N ≤ (32*constantFactor)*m := by
  change 16*s.A*s.H^32 ≤ _
  calc
    _ ≤ 16*(2*(256*s.u))*s.H^32 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.hi)
    _ = 32*((256*s.u)*s.H^32) := by ring
    _ ≤ _ := by rw [mul_assoc 32 constantFactor m]; exact Nat.mul_le_mul_left _ s.near

theorem axis : s.H^32 ≤ s.par.N := by
  have pos := s.big
  have lo := s.lo
  exact Nat.le_mul_of_pos_left _ (show 0 < 16*s.A by omega)

theorem locality : s.par.l ≤ 32 * (Nat.log 2 s.par.N) * s.H := by
  have h : s.H ≤ s.par.N := le_trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 0 < s.H by rw [s.logH]; positivity) (by decide : 1 ≤ (32 : ℕ))) s.axis
  have large := Nat.log_mono_right (b := 2) h
  rw [s.logH,Nat.log_pow (by decide)] at large
  have cap : 16*s.A ≤ 32*Nat.log 2 s.par.N := by
    have upper := s.hi
    omega
  change s.H * (16*s.A) ≤ _
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ cap

theorem tensor : ∃ E : Hom m s.par.N, Shape E s.par.l := Tensor.build s.cal

end Setup
end Direct.Parity
