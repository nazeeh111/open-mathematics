import TripLag

/-! A product on 37 sites is constant over the field of thirteen elements
only if one factor is constant. Reduction of a sign triple is injective. -/
namespace Legendre.Trip.Phase
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

abbrev K := ZMod 13
abbrev W := A K
private theorem prime : Nat.Prime 13 := by decide
local instance : Fact (Nat.Prime 13) := ⟨prime⟩
local instance : CharP W 13 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def]
    change Finsupp.single (0 : C) (n : K) = 0 ↔ _
    rw [Finsupp.single_eq_zero, ZMod.natCast_zmod_eq_zero_iff_dvd]
local instance : ExpChar W 13 := ExpChar.prime prime

def project : I →+* K where
  toFun z := z.re + 3*(z.im : K)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp; ring
  map_mul' := by
    intro x y
    simp only [mul_re, mul_im, Int.cast_add,Int.cast_sub,Int.cast_mul]
    have c : (3:K)*3 = -1-3 := by decide
    have e (u v w t : K) :
        (u*w-v*t)+3*(u*t+v*w-v*t)=(u+3*v)*(w+3*t) := by
      calc
        _ = u*w+3*u*t+3*v*w+(-1-3)*v*t := by ring
        _ = _ := by rw [← c]; ring
    exact e _ _ _ _

def proj : R →+* W where
  toFun z := encode (fun i => project (z i))
  map_zero' := by ext i : 1; simp
  map_one' := by ext i : 1; simp
  map_mul' := by
    intro a b
    ext i : 1
    rw [times,encode_apply,times,map_sum]
    simp
  map_add' := by intros; ext i : 1; simp [coeff_add]

@[simp] theorem proj_apply (x : R) (i : C) : proj x i = project (x i) :=
  encode_apply _ _

def Flat (x : W) := ∀ i j, x i = x j

theorem flat_mul {v : W} (a : W) (h : Flat v) : Flat (a*v) := by
  intro i j
  rw [times,times]
  exact sum_congr rfl fun k _ => congrArg (a k * ·) (h _ _)

def stretch (e : W) (k : C) : W := ∑ i, single (k*i) (e i)

theorem stretch_exp (e : W) (k : C) : (stretch e k) ^ (13:ℕ) = stretch e (13*k) := by
  change frobenius W 13 (∑ i, single (k*i) (e i)) = _
  rw [map_sum,stretch]
  apply sum_congr rfl
  intro i _
  change (single (k*i) (e i) : W) ^ (13:ℕ) = single (13*k*i) (e i)
  have h : ∀ x : K, x^13=x := by decide
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul,h,show ((13:ℕ):C) = 13 by decide,mul_assoc]

private def visit (k : C) : ℕ :=
  ([0,0,23,22,10,25,9,16,33,8,12,6,32,1,3,11,20,17,31,
    13,35,2,29,21,19,14,24,30,26,15,34,27,7,28,4,5,18] : List ℕ)[k.val]?.getD 0

private theorem powers : ∀ k : C, k ≠ 0 → (13:C)^(visit k) = k := by
  decide

theorem stretch_flat {e d : W} (h : Flat (e*d))
    {k : C} (hk : k ≠ 0) : Flat (stretch e k * d) := by
  rw [← powers k hk]
  suffices ∀ m : ℕ, Flat (stretch e (13^m) * d) from this (visit k)
  intro m
  induction m with
  | zero =>
    rw [pow_zero]
    have ha : stretch e 1 = e := by
      unfold stretch
      simp only [one_mul]
      exact expand e
    rwa [ha]
  | succ m ih =>
    rw [pow_succ',← stretch_exp]
    have t := flat_mul (stretch e (13^m) ^ (12:ℕ)) ih
    rwa [← mul_assoc,← pow_succ] at t

theorem sum_sites (f : C → K) (s i : C) :
    (∑ t : C, f (s-t*i)) = if i=0 then 37*f s else ∑ t, f t := by
  by_cases h : i=0
  · simp [h,C,ZMod.card,nsmul_eq_mul]
  rw [if_neg h]
  obtain ⟨u,rfl⟩ := unitMod (by decide) _ h
  simpa [Units.mulRight_apply] using Equiv.sum_comp ((Units.mulRight u).trans (Equiv.subLeft s)) f

theorem convolution (e : W) (k : C) (x : W) (s : C) :
    (stretch e k * x) s = ∑ i, e i * x (s-k*i) := by
  rw [stretch,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm (-(k*i))]

theorem mixed {e d : W} (h : Flat (e*d)) (s b k : C) :
    (∑ i, e i * (d (s-k*i)-d (s-k*(i-b)))) = 0 := by
  by_cases p : k = 0
  · simp [p]
  have r (i : C) : s-k*(i-b) = s+k*b-k*i := by ring
  calc
    _ = (∑ i, e i * d (s-k*i)) - (∑ i, e i * d (s+k*b-k*i)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [r,mul_sub]
    _ = 0 := by rw [← convolution,← convolution,stretch_flat h p s (s+k*b),sub_self]

theorem flat_aux {e d : W} (h : Flat (e*d))
    {b : C} (ne : e 0 ≠ e b) (s : C) :
    (37 : K) * d s = ∑ i, d i := by
  have bn : b ≠ 0 := fun eq => ne (by rw [eq])
  have g := congrArg (fun f : C → K => ∑ i, f i) (funext (mixed h s b))
  dsimp only at g
  rw [sum_comm] at g
  let dt : K := 37*d s - ∑ i, d i
  have c (i : C) :
      (∑ k, e i * (d (s-k*i)-d (s-k*(i-b)))) =
      (if i=0 then e 0*dt else 0) - (if i=b then e b*dt else 0) := by
    rw [← mul_sum,sum_sub_distrib,sum_sites,sum_sites]
    by_cases h0 : i=0
    · subst i; simp [bn,Ne.symm bn,dt]
    by_cases h1 : i=b
    · subst i; simp [bn,dt,mul_sub]
    simp [h0,h1,sub_eq_zero]
  simp only [c,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sum_const_zero] at g
  have z : (e 0-e b)*dt = 0 := by rw [sub_mul]; exact g
  apply sub_eq_zero.mp
  apply (unitMod prime _ (sub_ne_zero.mpr ne)).mul_left_cancel
  rw [mul_zero]
  exact z

theorem flat_factor {e d : W} (h : Flat (e*d)) : Flat e ∨ Flat d := by
  by_cases f : ∀ i, e 0=e i
  · exact Or.inl (fun i j => (f i).symm.trans (f j))
  obtain ⟨b,hb⟩ := not_forall.mp f
  refine Or.inr (fun i j => ?_)
  apply (unitMod prime (37:K) (by decide)).mul_left_cancel
  exact (flat_aux h hb i).trans (flat_aux h hb j).symm

theorem letters_equal {x y z u v w : ℤ}
    (a : x=1 ∨ x= -1) (b : y=1 ∨ y= -1) (c : z=1 ∨ z= -1)
    (d : u=1 ∨ u= -1) (e : v=1 ∨ v= -1) (f : w=1 ∨ w= -1)
    (h : project (half x y z)=project (half u v w)) :
    half x y z=half u v w := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    rcases c with rfl|rfl <;> rcases d with rfl|rfl <;>
    rcases e with rfl|rfl <;> rcases f with rfl|rfl <;>
    revert h <;> decide

theorem flat_part {a : SignWord} (ha : signs a) {i : N} (h : Flat (proj (part a i))) :
    ∀ j k, part a i j = part a i k := by
  intro j k
  have eq := h j k
  simp only [proj_apply,part,encode_apply] at eq ⊢
  exact letters_equal (ha _) (ha _) (ha _) (ha _) (ha _) (ha _) eq

end
end Legendre.Trip.Phase
