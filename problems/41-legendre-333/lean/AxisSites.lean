import TripCoordinates
import Disagreements
import Nine

/-! The two mask columns at j=0, derived from the sign equations. -/
namespace Legendre.Axis
open Finset Binary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

abbrev R := ZMod 9
abbrev J := ZMod 37
abbrev site := Trip.loc
abbrev Word := ZMod 333 → ℤ

structure Shape (D : Binary.C → F) : Prop where
  flipJ : ∀ r j, D (site r (-j)) = D (site r j)
  flipR : ∀ r j, D (site (-r) j) = D (site r j)
  step : ∀ r j, D (site (4*r) j) = D (site r j)

@[simp] theorem site_neg (r : R) (j : J) : site (-r) (-j) = -site r j :=
  map_neg Trip.crt.symm (r,j)

theorem surj_site (v : Binary.C) : ∃ r j, v=site r j :=
  ⟨(Trip.crt v).1,(Trip.crt v).2,(Trip.crt.symm_apply_apply v).symm⟩

theorem Shape.symmetric {D : Binary.C → F} (h : Shape D) (v : Binary.C) :
    D (-v)=D v := by
  obtain ⟨r,j,rfl⟩ := surj_site v
  rw [← site_neg,h.flipR,h.flipJ]

theorem odd_sum {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (odd : ∀ x : G, -x=x → x=0) (D : G → F)
    (sym : ∀ x, D (-x) = D x) : ∑ x, D x = D 0 := by
  have h : ∑ x ∈ univ.erase (0:G), D x = 0 := by
    apply sum_involution (fun i _ => -i)
    · intro i _
      rw [sym,plus_self]
    · intro i hi _ hh
      exact (mem_erase.mp hi).1 (odd i hh)
    · intro i _
      exact neg_neg i
    · intro i hi
      exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hi).1,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ (0:G)),h,add_zero]

theorem both_sums {a b : Word} (h : IsPair a b) :
    ∑ i, mask a b i = 0 ∧ ∑ i, revMask a b i = 0 := by
  have a0 : ∑ i, bit a i = 0 := by
    unfold bit
    rw [← Int.cast_sum,neg_sum (fun i => (h.1 i).1) h.2.1]
    decide
  have b0 : ∑ i, bit b i = 0 := by
    unfold bit
    rw [← Int.cast_sum,neg_sum (fun i => (h.1 i).2) h.2.2.1]
    decide
  have b1 : ∑ i, bit b (-i) = 0 :=
    (Equiv.sum_comp (Equiv.neg Binary.C) (bit b)).trans b0
  simp only [mask,revMask,sum_add_distrib,a0,b0,b1,add_zero,and_self]

theorem swap_axis {a b : Word} (h : Shape (revMask a b)) :
    revMask b a = revMask a b := by
  funext i
  rw [← h.symmetric i]
  simp [revMask,add_comm]

theorem sum_sites {M : Type} [AddCommMonoid M] (f : Binary.C → M) :
    ∑ i, f i = ∑ r : R, ∑ j : J, f (site r j) := by
  rw [← Equiv.sum_comp Trip.crt.symm.toEquiv f,Fintype.sum_prod_type]
  rfl

theorem site_sub (r i : R) (j : J) :
    site r 0 - site i j = site (r-i) (-j) := by
  rw [sub_eq_add_neg,← site_neg,← Trip.loc_add,zero_add,sub_eq_add_neg]

theorem pair_at_zero {D E : Binary.C → F} (h : Shape D) (k : Shape E) (s : R) :
    conv D E (site s 0) = ∑ r : R, D (site r 0)*E (site (s-r) 0) := by
  rw [conv,sum_sites]
  refine sum_congr rfl fun i _ => ?_
  let f := fun j : J => D (site i j)*E (site (s-i) (-j))
  have sym : ∀ j, f (-j)=f j := by
    intro j
    dsimp only [f]
    rw [neg_neg,h.flipJ,k.flipJ]
  simp only [site_sub]
  exact (odd_sum (G:=J) (by decide) f sym).trans (by simp [f])

def values (x y : F) (r : R) : F :=
  if r=0 then 0 else if r=3 ∨ r=6 then x else y

theorem values_at {D : Binary.C → F} (h : Shape D) (zero : ∑ i, D i = 0) :
    ∀ r, D (site r 0) = values (D (site 3 0)) (D (site 1 0)) r := by
  have hodd : ∀ i : Binary.C, -i=i → i=0 := by
    intro i hi
    have eq : i+i=0 := by nth_rw 1 [← hi]; exact neg_add_cancel i
    have d : (167 : Binary.C) * (i+i)=i := by
      rw [← two_mul,← mul_assoc,show (167:Binary.C)*2=1 by decide,one_mul]
    rw [eq,mul_zero] at d
    exact d.symm
  have first : D (site 0 0) = 0 := by
    rw [show site 0 0 = 0 from (Trip.loc_zero ..).mpr ⟨rfl,rfl⟩]
    exact (odd_sum hodd D h.symmetric).symm.trans zero
  have four : D (site 4 0) = D (site 1 0) := by simpa using h.step 1 0
  have seven : D (site 7 0) = D (site 1 0) := by
    rw [show (7:R) = 4*4 by decide,h.step,four]
  have cases9 : ∀ r : R, r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by decide
  intro r
  rcases cases9 r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact first
  · rfl
  · exact (congrArg (fun i => D (site i 0)) (show (2:R)= -7 by decide)).trans ((h.flipR 7 0).trans seven)
  · rfl
  · exact four
  · exact (congrArg (fun i => D (site i 0)) (show (5:R)= -4 by decide)).trans ((h.flipR 4 0).trans four)
  · exact (congrArg (fun i => D (site i 0)) (show (6:R)= -3 by decide)).trans (h.flipR 3 0)
  · exact seven
  · exact (congrArg (fun i => D (site i 0)) (show (8:R)= -1 by decide)).trans (h.flipR 1 0)

private theorem force : ∀ x y u v : F,
    (∑ r, values x y r * values u v (1-r)) = 1 →
    (∑ r, values x y r * values u v (3-r)) = 1 →
    ∀ r, values x y r = (if r=0 then 0 else 1) ∧
      values u v r = (if r=0 then 0 else 1) := by decide

theorem center {a b : Word} (h : IsPair a b)
    (d : Shape (mask a b)) (e : Shape (revMask a b)) (r : R) :
    mask a b (site r 0) = (if r=0 then 0 else 1) ∧
    revMask a b (site r 0) = (if r=0 then 0 else 1) := by
  have f := values_at d (both_sums h).1
  have g := values_at e (both_sums h).2
  have h1 := inverse h d.symmetric (site 1 0)
  have h3 := inverse h d.symmetric (site 3 0)
  rw [pair_at_zero d e,if_neg (by simp [site]; decide)] at h1 h3
  rw [f,g]
  apply force
  · simpa only [← f,← g] using h1
  · simpa only [← f,← g] using h3

end
end Legendre.Axis
