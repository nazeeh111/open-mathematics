import TripCoordinates

/-! Exact correlation identities for the three channels. -/
namespace Legendre.Trip
open Finset Eis
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

def pack (c : X → ℤ) (r : N) (s : C) : I :=
  raw (c (loc r s)) (c (loc (r+3) s)) (c (loc (r+6) s))

theorem pack_sum (c : X → X → ℤ) (r : N) (s : C) :
    pack (fun j => ∑ i, c i j) r s = ∑ i, pack (c i) r s := by
  let u : I →+ ℤ := ⟨⟨fun z => z.re, rfl⟩, fun _ _ => rfl⟩
  let v : I →+ ℤ := ⟨⟨fun z => z.im, rfl⟩, fun _ _ => rfl⟩
  apply Eis.ext
  · change _ = u (∑ i, pack (c i) r s)
    rw [map_sum]
    change (∑ i, c i (loc r s)) - (∑ i, c i (loc (r+6) s)) = _
    rw [← sum_sub_distrib]
    rfl
  · change _ = v (∑ i, pack (c i) r s)
    rw [map_sum]
    change (∑ i, c i (loc (r+3) s)) - (∑ i, c i (loc (r+6) s)) = _
    rw [← sum_sub_distrib]
    rfl

theorem pack_word (w : SignWord) (r : N) (s : C) :
    pack (corr w) r s =
    ∑ j : C, ∑ t : N, (w (loc t j):I) * tri w (t+r) (j+s) := by
  unfold corr
  rw [pack_sum (fun i j => w i * w (i+j))]
  rw [← Equiv.sum_comp crt.symm.toEquiv, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  change pack (fun x => w (loc t j) * w (loc t j+x)) r s = _
  unfold pack tri
  simp only [← loc_add, ← add_assoc]
  ext <;> simp [raw] <;> ring

theorem tri_shift (w : SignWord) (i : N) (j : C) :
    tri w (i+3) j = (rho:I)^2 * tri w i j := by
  have e : (i+3)+3 = i+6 := by rw [add_assoc,show (3:N)+3=6 by decide]
  have u : (i+3)+6 = i := by rw [add_assoc,show (3:N)+6=0 by decide, add_zero]
  unfold tri
  rw [e,u]
  ext <;> simp [raw,pow_two,rho]

theorem tri_shift2 (w : SignWord) (i : N) (j : C) :
    tri w (i+6) j = (rho:I) * tri w i j := by
  have e : (i+3)+3 = i+6 := by rw [add_assoc,show (3:N)+3=6 by decide]
  rw [← e, tri_shift,tri_shift,← mul_assoc,← pow_add,show 2+2=3+1 by decide,
    pow_succ,cube,one_mul]

def sectionSum (f : N → I) (t : N) := f t + f (t+3) + f (t+6)

theorem sum_nine (f : N → I) :
    (∑ i, f i) = sectionSum f 0 + sectionSum f 1 + sectionSum f (-1) := by
  have h : (univ : Finset N) =
      {0,0+3,0+6,1,1+3,1+6,-1,-1+3,-1+6} := by decide
  rw [h]
  unfold sectionSum
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

theorem three_sum (w : SignWord) (t r : N) (j s : C) :
    sectionSum (fun i => (w (loc i j):I) * tri w (i+r) (j+s)) t =
       conjugate (tri w t j) * tri w (t+r) (j+s) := by
  have e : t+3+r=t+r+3 := by ring
  have u : t+6+r=t+r+6 := by ring
  unfold sectionSum
  dsimp only
  rw [e,u,tri_shift,tri_shift2]
  generalize tri w (t+r) (j+s) = z
  ext <;> simp [rho,tri,raw,pow_two] <;> ring

def slot (w : SignWord) (t r : N) (s : C) : I :=
    (adj (part w t)*part w r) s

theorem block_sum {w : SignWord} (h : signs w) (t r : N) (s : C) :
    (∑ j : C, conjugate (tri w t j) * tri w r (j+s)) = 4*slot w t r s := by
  rw [slot,val_prod,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [tri_half h,tri_half h,map_mul,map_ofNat]
  ring

theorem pack_blocks {w : SignWord} (h : signs w) (r : N) (s : C) :
    pack (corr w) r s =
     4*(slot w 0 r s + slot w 1 (1+r) s + slot w (-1) (-1+r) s) := by
  rw [pack_word]
  simp only [sum_nine,three_sum,sum_add_distrib,block_sum h,zero_add]
  ring

theorem slot_shift (w : SignWord) (h : signs w) (t : N) (s : C) :
    slot w t 2 s = (rho:I)^2 * slot w t (-1) s := by
  have q (i : C) : 2 * part w 2 i = (rho:I)^2 * (2*part w (-1) i) := by
    rw [← tri_half h, ← tri_half h]
    exact tri_shift w (-1) i
  have z (i : C) : part w 2 i = (rho:I)^2 * part w (-1) i := by
    have a := q i
    rw [mul_left_comm _ (2:I)] at a
    apply Eis.ext
    · apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      simpa only [mul_re,num_im,num_re,zero_mul,sub_zero] using congrArg Eis.re a
    · apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      simpa only [mul_im,num_im,num_re,zero_mul,zero_add,add_zero,sub_zero] using congrArg Eis.im a
  rw [slot,slot,val_prod,val_prod,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [z,mul_left_comm]

end
end Legendre.Trip
