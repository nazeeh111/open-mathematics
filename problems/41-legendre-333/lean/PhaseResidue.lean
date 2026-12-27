import TripLag

/-! In either characteristic-three field, the two differentiated lag
equations and their changes determine the possible residues. -/
namespace Legendre.Trip.Phase
set_option maxHeartbeats 1800000

variable {K : Type*} [Field K] [CharP K 3]

private theorem fourth_root (t : K) (h : t^4=t) : t=0 ∨ t=1 := by
  by_cases ht : t=0
  · exact Or.inl ht
  have v : t^3=1 := by
    apply mul_right_cancel₀ ht
    rw [← pow_succ,one_mul,h]
  have c : (3 : K)=0 := by
    exact_mod_cast CharP.cast_eq_zero K 3
  have p : (t-1)^3=0 := by
    calc
      _ = t^3-1+3*(t-t^2) := by ring
      _ = _ := by rw [c,v]; ring
  right
  by_contra hn
  exact (pow_ne_zero 3 (sub_ne_zero.mpr hn)) p

theorem field_constraints (s : K ≃+* K) (inv : ∀ t, s (s t) = t)
    (x y z w D d : K) (hD : D ≠ 0) (hd : d ≠ 0)
    (a : s z*w=s w*z)
    (b : s y*w-s w*x=d*(s x*y-s y*z))
    (c : s z*D=s D*z)
    (f : s y*D=s D*x) :
    z*(x-y)=0 ∧ z*y*(y-z)=0 := by
  by_cases hz : z=0
  · simp [hz]
  have zc : s z ≠ 0 := by simpa only [ne_eq,map_eq_zero] using hz
  have h : x*s z=s y*z := by
    apply mul_right_cancel₀ hD
    linear_combination x*c - z*f
  have l : s y*w-s w*x=0 := by
    apply mul_right_cancel₀ zc
    linear_combination s y*a - s w*h
  rw [l,eq_comm] at b
  have u := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left hd)
  have v := congrArg s h
  rw [map_mul,map_mul,inv,inv] at v
  have v2 : y^2*s z=s y*z^2 := by
    linear_combination z*u-y*v
  have v3 := congrArg s v2
  rw [map_mul,map_mul,map_pow,map_pow,inv,inv] at v3
  have k : y^4=y*z^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 zc)
    linear_combination (y^2*s z+s y*z^2)*v2+z^3*v3
  have hy : (y/z)^4=y/z := by
    rw [div_pow,k,show z^4=z*z^3 by ring,
      mul_div_mul_right _ _ (pow_ne_zero 3 hz)]
  rcases fourth_root (y/z) hy with t|t
  · have hy0 := (div_eq_zero_iff.mp t).resolve_right hz
    rw [hy0,map_zero,zero_mul] at h
    have x0 := (mul_eq_zero.mp h).resolve_right zc
    simp [hy0,x0]
  · have hyz := (div_eq_one_iff_eq hz).mp t
    rw [hyz,mul_comm (s z) z] at h
    have eq := mul_right_cancel₀ zc h
    simp [hyz,eq]

end Legendre.Trip.Phase
