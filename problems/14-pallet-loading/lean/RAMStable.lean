import RAMBounds

/-! All intermediate Farey columns stay within the denominator cap
or one. The invariant also covers equal residuals, a zero numerator,
and noncoprime inputs. This permits charging an eager evaluation,
including alternatives that the decision procedure would skip. -/

namespace PalletLoading.Waste.RAM.Stair
variable {N A a : ℤ} {z : Gap}

structure Stable (N A a : ℤ) (z : Gap) : Prop where
  qp : 0<z.q
  rp : 0<z.r
  qmax : z.q≤max N 1
  rmax : z.r≤max N 1
  nl : -z.q≤z.l
  pl : z.l≤z.q
  nh : -z.r≤z.h
  ph : z.h≤z.r
  left : 0≤z.left A a
  right : 0≤z.right A a

theorem mirror_left (z : Gap) (A a : ℤ) :
    z.mirror.left (-A) a=z.right A a := by
  unfold Gap.left Gap.mirror Gap.right
  dsimp
  ring

theorem mirror_right (z : Gap) (A a : ℤ) :
    z.mirror.right (-A) a=z.left A a := by
  unfold Gap.left Gap.mirror Gap.right
  dsimp
  ring

theorem Stable.flip (h : Stable N A a z) : Stable N (-A) a z.mirror := by
  have l := h.left
  have r := h.right
  rw [← mirror_right] at l
  rw [← mirror_left] at r
  obtain ⟨u,v,k,w,p,q,s,t,_,_⟩ := h
  refine ⟨v,u,w,k,?_,?_,?_,?_,r,l⟩ <;> dsimp only [Gap.mirror] <;> omega

theorem Stable.seed (N : ℤ) (lo : 0≤A) (hi : A≤a) :
    Stable N A a ⟨0,1,1,1⟩ := by
  constructor <;> simp only [Gap.left,Gap.right,mul_zero,mul_one] <;> omega

theorem Stable.grow (h : Stable N A a z) (room : z.q+z.r≤N)
    (side : z.right A a≤z.left A a) : Stable N A a (Gap.grow N A a z) := by
  let x := z.left A a
  let y := z.right A a
  let k := Gap.run N A a z
  have lx : 0≤x := h.left
  have ry : 0≤y := h.right
  have ord : y≤x := side
  have eq : k=min ((x-1)/y) ((N-z.q)/z.r) := rfl
  have qq := h.qp
  have rr := h.rp
  have pos : 0≤k := by
    rw [eq]
    apply le_min
    · rcases eq_or_lt_of_le ry with e|e
      · rw [← e,Int.ediv_zero]
      exact Int.ediv_nonneg (by omega) ry
    · exact Int.ediv_nonneg (by omega) rr.le
  have short : k*z.r≤N-z.q := (Int.le_ediv_iff_mul_le rr).mp (by rw [eq]; exact min_le_right _ _)
  have left : k*y≤x := by
    rcases eq_or_lt_of_le ry with e|e
    · rw [← e,mul_zero]; exact lx
    have w : k*y≤x-1 := (Int.le_ediv_iff_mul_le e).mp (by rw [eq]; exact min_le_left _ _)
    omega
  have high := mul_le_mul_of_nonneg_left h.ph pos
  have low := mul_le_mul_of_nonneg_left h.nh pos
  rw [mul_neg] at low
  have ll := h.nl
  have ul := h.pl
  have prod := mul_nonneg pos rr.le
  have act : (Gap.grow N A a z).left A a=x-k*y := by
    change A*(z.q+k*z.r)-a*(z.l+k*z.h)=_
    unfold x y Gap.left Gap.right
    ring
  refine ⟨?_,rr,?_,h.rmax,?_,?_,h.nh,h.ph,?_,h.right⟩
  · change 0<z.q+k*z.r
    omega
  · change z.q+k*z.r≤_
    omega
  · change -(z.q+k*z.r)≤z.l+k*z.h
    omega
  · change z.l+k*z.h≤z.q+k*z.r
    omega
  · rw [act]
    omega

theorem Stable.step (h : Stable N A a z) (room : z.q+z.r≤N) :
    Stable N A a (Gap.step N A a z) := by
  rw [Gap.step]
  split
  · rename_i left
    exact h.grow room left.le
  rename_i right
  have p := h.flip.grow (by change z.r+z.q≤N; omega)
    (by rw [mirror_right,mirror_left]; omega)
  simpa only [neg_neg] using p.flip

theorem Stable.bounds {k : ℕ} (h : Stable N A a z) (size : Fits k N.natAbs) (p : 0<k) :
    Fits k z.l.natAbs ∧ Fits k z.q.natAbs ∧ Fits k z.h.natAbs ∧ Fits k z.r.natAbs := by
  have big := one_fit p
  obtain ⟨u,v,j,s,l,r,d,f,_,_⟩ := h
  unfold Fits at *
  omega

#print axioms Stable.step
#print axioms Stable.bounds
end PalletLoading.Waste.RAM.Stair
