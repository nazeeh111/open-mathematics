import TripReduction

/-! Decimating the annihilator in characteristic 167. -/
namespace Legendre.Trip
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 20000

local instance : CharP S 167 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : B) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ← ZMod.natCast_zmod_eq_zero_iff_dvd]
    constructor
    · exact fun h => congrArg Eis.re h
    · exact fun h => Eis.ext h rfl
local instance : ExpChar S 167 := ExpChar.prime (by decide)

def dil (e : R) (k : C) : S := ∑ i, single (k*i) (castE 167 (e i))

theorem dil_exp (e : R) (k : C) (self : adj e = e) :
    (dil e k) ^ (167:ℕ) = dil e (18*k) := by
  change frobenius S 167 (∑ i, single (k*i) (castE 167 (e i))) =
    ∑ i, single (18*k*i) (castE 167 (e i))
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg C) _ _ ?_
  intro i
  change (single (k*i) (castE 167 (e i)) : S) ^ (167:ℕ) =
    (single (18*k * -i) (castE 167 (e (-i))) : S)
  have b : conjugate (e i) = e (-i) := by
    have q := congrArg (fun f : R => f (-i)) self
    dsimp only at q
    rwa [adj_apply,neg_neg] at q
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul,frob167,b]
  have eq : ((167:ℕ) : C) * (k*i) = 18*k * -i := by
    rw [show ((167:ℕ):C) = -18 by decide]
    ring
  rw [eq]

-- A witnessing exponent for each nonzero site in the orbit of 1 under 18.
private def visit (k : C) : ℕ :=
  ([0,0,17,10,34,31,27,4,15,20,12,6,8,7,21,5,32,11,1,19,29,14,23,3,25,26,
    24,30,2,33,22,9,13,16,28,35,18] : List ℕ)[k.val]?.getD 0

private theorem powers : ∀ k : C, k ≠ 0 → (18:C)^(visit k) = k := by
  decide

theorem dil_ann {e d : R} (self : adj e = e) (h : reduce 167 (e*d) = 0)
    {k : C} (hk : k ≠ 0) : dil e k * reduce 167 d = 0 := by
  rw [← powers k hk]
  suffices ∀ m : ℕ, dil e (18^m) * reduce 167 d = 0 from this (visit k)
  intro m
  induction m with
  | zero =>
    rw [pow_zero]
    have ha : dil e 1 = reduce 167 e := by
      unfold dil
      simp only [one_mul]
      ext j : 1
      rw [coeff_sum,reduce_apply]
      simp only [AddMonoidAlgebra.single_apply,sum_ite_eq',mem_univ,if_true]
    rw [ha,← map_mul,h]
  | succ m ih =>
    rw [pow_succ',← dil_exp e _ self]
    calc
      _ = dil e (18^m) ^ (166:ℕ) * (dil e (18^m) * reduce 167 d) := by
            rw [← mul_assoc,← pow_succ]
      _ = 0 := by rw [ih,mul_zero]

theorem sumSites (f : C → B) (s i : C) :
    (∑ t : C, f (s-t*i)) = if i=0 then 37*f s else ∑ t, f t := by
  by_cases h : i=0
  · simp [h,C,ZMod.card,nsmul_eq_mul]
  rw [if_neg h]
  obtain ⟨u,rfl⟩ := unitMod (by decide) _ h
  simpa [Units.mulRight_apply] using Equiv.sum_comp ((Units.mulRight u).trans (Equiv.subLeft s)) f

theorem dil_conv (e : R) (k : C) (x : S) (s : C) :
    (dil e k * x) s = ∑ i, castE 167 (e i) * x (s-k*i) := by
  rw [dil,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm (-(k*i))]

theorem mixed_difference {e d : R} (self : adj e = e) (h : reduce 167 (e*d) = 0)
    (s b k : C) :
    (∑ i, castE 167 (e i) * (reduce 167 d (s-k*i)-reduce 167 d (s-k*(i-b)))) = 0 := by
  by_cases p : k = 0
  · simp [p]
  have u := dil_ann self h p
  have f (j : C) : ∑ i, castE 167 (e i) * reduce 167 d (j-k*i) = 0 := by
    rw [← dil_conv,u,coeff_zero]
  have r (i : C) : s-k*(i-b) = s+k*b-k*i := by ring
  calc
    _ = (∑ i, castE 167 (e i) * reduce 167 d (s-k*i)) -
         (∑ i, castE 167 (e i) * reduce 167 d (s+k*b-k*i)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [r,mul_sub]
    _ = 0 := by rw [f,f,sub_zero]

theorem flat_aux {e d : R} (self : adj e = e) (h : reduce 167 (e*d) = 0)
    {b : C} (ne : castE 167 (e 0) ≠ castE 167 (e b)) (s : C) :
    (37 : B) * reduce 167 d s = ∑ i, reduce 167 d i := by
  let v : C → B := fun i => reduce 167 d i
  have bn : b ≠ 0 := fun eq => ne (by rw [eq])
  have g := congrArg (fun f : C → B => ∑ i, f i) (funext (mixed_difference self h s b))
  dsimp only at g
  rw [sum_comm] at g
  let dt : B := 37*v s - ∑ i, v i
  have c (i : C) :
      (∑ k, castE 167 (e i) * (reduce 167 d (s-k*i)-reduce 167 d (s-k*(i-b)))) =
      (if i=0 then castE 167 (e 0)*dt else 0) - (if i=b then castE 167 (e b)*dt else 0) := by
    change (∑ k, castE 167 (e i) * (v (s-k*i)-v (s-k*(i-b)))) = _
    rw [← mul_sum,sum_sub_distrib,sumSites,sumSites]
    by_cases h0 : i=0
    · subst i; simp [bn,Ne.symm bn,dt]
    by_cases h1 : i=b
    · subst i; simp [bn,dt,mul_sub]
    simp [h0,h1,sub_eq_zero]
  simp only [c,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sum_const_zero] at g
  have z : (castE 167 (e 0)-castE 167 (e b))*dt = 0 := by
    rw [sub_mul]; exact g
  exact sub_eq_zero.mp (cancel167 (sub_ne_zero.mpr ne) z)

theorem coeff_flat {e d : R} (self : adj e = e) (h : reduce 167 (e*d) = 0)
    {b : C} (ne : castE 167 (e 0) ≠ castE 167 (e b)) (i j : C) :
    castE 167 (d i) = castE 167 (d j) := by
  have r := (flat_aux self h ne i).trans (flat_aux self h ne j).symm
  have q : (37 : B) ≠ 0 := by decide
  suffices reduce 167 d i = reduce 167 d j by simpa using this
  exact sub_eq_zero.mp (cancel167 q (by rw [mul_sub]; exact sub_eq_zero.mpr r))

end
end Legendre.Trip
