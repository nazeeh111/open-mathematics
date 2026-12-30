import ProfileDescent
import ProfilePair

/-! A support-function test for a multiple of a bounded profile hull.
Only nonnegative integer coefficients are needed. A passing integer
point is a sum of P profiles of at most three different kinds. -/

namespace PalletLoading.Support.Sampling.Profile.Three
open Finset

/-- All integer support directions in the nonnegative quadrant.
The two axis directions are included. -/
def Hull (H a b U P X Y : ℕ) : Prop :=
  ∀ m n : ℕ, ∃ A, Valid H a b U A ∧ m*X+n*Y≤P*(m*A.1+n*A.2)

variable {H a b U P X Y : ℕ}

private def clip (m : ℤ) (x : ℕ) := if m<0 then 0 else x

private theorem clip_le (m : ℤ) (x : ℕ) : clip m x≤x := by
  unfold clip
  split <;> omega

private theorem clip_eq (m : ℤ) (x : ℕ) : m*(clip m x:ℤ)=(m.toNat:ℤ)*x := by
  unfold clip
  split
  · next h => simp [Int.toNat_of_nonpos h.le]
  · next h => rw [Int.toNat_of_nonneg (le_of_not_gt h)]

private theorem Hull.signed (h : Hull H a b U P X Y) (m n : ℤ) :
    ∃ A, Valid H a b U A ∧ m*X+n*Y≤(P:ℤ)*(m*A.1+n*A.2) := by
  obtain ⟨A,va,u⟩ := h m.toNat n.toNat
  refine ⟨(clip m A.1,clip n A.2),⟨(clip_le m A.1).trans va.1,
    (Nat.add_le_add (Nat.mul_le_mul_right b (clip_le m A.1))
      (Nat.mul_le_mul_right a (clip_le n A.2))).trans va.2⟩,?_⟩
  dsimp only
  rw [clip_eq,clip_eq]
  apply le_trans (b:= (m.toNat:ℤ)*X+(n.toNat:ℤ)*Y)
  · exact add_le_add (mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg X))
      (mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg Y))
  · exact_mod_cast u

private theorem rational (ha : 0<a) (hp : 0<P) (h : Hull H a b U P X Y) :
    ∃ D, 0<D ∧ Mix H a b U P X Y D := by
  classical
  let O : ℕ × ℕ := (0,0)
  have origin : Valid H a b U O := by simp [Valid,O]
  by_cases null : X+Y=0
  · have x : X=0 := by omega
    have y : Y=0 := by omega
    exact ⟨1,by decide,O,O,O,P,0,0,origin,origin,origin,by simp,by simp [x,O],by simp [y,O]⟩
  let S := (range (U+1) ×ˢ range (H+1)).filter (Valid H a b U)
  let d (A : ℕ × ℕ) := (X:ℤ)*A.2-(Y:ℤ)*A.1
  let e (A : ℕ × ℕ) := (P:ℤ)*((A.1:ℤ)+A.2)-((X:ℤ)+Y)
  have support (m n : ℤ) : ∃ A ∈ S, 0≤m*d A+n*e A := by
    obtain ⟨A,va,t⟩ := h.signed (n*P-m*Y) (n*P+m*X)
    have ly : A.2≤H := (Nat.le_mul_of_pos_right A.2 ha).trans
      ((Nat.le_add_left _ _).trans va.2)
    refine ⟨A,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le va.1),mem_range.mpr (Nat.lt_succ_of_le ly)⟩,va⟩,?_⟩
    have pos : (0:ℤ)<P := by exact_mod_cast hp
    apply le_of_mul_le_mul_left _ pos
    unfold d e
    linarith only [t]
  obtain ⟨A,ha,B,hb,M,N,size,ray,far⟩ := pair S d e support
  let D := M*(A.1+A.2)+N*(B.1+B.2)
  have bound : (X+Y)*(M+N)≤P*D := by
    unfold e at far
    have e' : ((X:ℤ)+Y)*((M:ℤ)+N)≤
        (P:ℤ)*((M:ℤ)*(A.1+(A.2:ℤ))+(N:ℤ)*(B.1+(B.2:ℤ))) := by linarith only [far]
    exact_mod_cast e'
  have pos : 0<D := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at bound
    exact not_lt_of_ge bound (Nat.mul_pos (Nat.pos_of_ne_zero null) size)
  have cross : M*X*A.2+N*X*B.2=M*Y*A.1+N*Y*B.1 := by
    unfold d at ray
    have c : (M:ℤ)*X*A.2+(N:ℤ)*X*B.2=(M:ℤ)*Y*A.1+(N:ℤ)*Y*B.1 := by
      linarith only [ray]
    exact_mod_cast c
  refine ⟨D,pos,A,B,O,(X+Y)*M,(X+Y)*N,P*D-(X+Y)*(M+N),
    (mem_filter.mp ha).2,(mem_filter.mp hb).2,origin,?_,?_,?_⟩
  · rw [← mul_add,Nat.add_sub_of_le bound]
  · simp only [O,mul_zero,add_zero,D]
    linarith only [cross]
  · simp only [O,mul_zero,add_zero,D]
    linarith only [cross]

theorem Hull.integral (ha : 0<a) (hp : 0<P) (h : Hull H a b U P X Y) :
    Mix H a b U P X Y 1 := by
  obtain ⟨D,pos,q⟩ := rational ha hp h
  exact q.integral pos

theorem Mix.hull (h : Mix H a b U P X Y 1) : Hull H a b U P X Y := by
  obtain ⟨A,B,C,p,q,r,va,vb,vc,total,hx,hy⟩ := h
  rw [mul_one] at total
  rw [one_mul] at hx hy
  intro m n
  let f (A : ℕ × ℕ) := m*A.1+n*A.2
  obtain ⟨T,mem,best⟩ := exists_max_image ({A,B,C} : Finset (ℕ × ℕ)) f (by simp)
  have valid : Valid H a b U T := by
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with e|e|e <;> subst T <;> assumption
  refine ⟨T,valid,?_⟩
  have left := Nat.mul_le_mul_left p (best A (by simp))
  have middle := Nat.mul_le_mul_left q (best B (by simp))
  have right := Nat.mul_le_mul_left r (best C (by simp))
  unfold f at left middle right
  rw [← total,← hx,← hy]
  linarith only [left,middle,right]

theorem from_profiles (ha : 0<a) (hp : 0<P) (u v : Fin P → ℕ)
    (fit : ∀ i, Valid H a b U (u i,v i)) : Mix H a b U P (∑ i, u i) (∑ i, v i) 1 := by
  apply Hull.integral ha hp
  intro m n
  obtain ⟨t,_,best⟩ := exists_max_image univ (fun i => m*u i+n*v i)
    ⟨⟨0,hp⟩,mem_univ _⟩
  refine ⟨(u t,v t),fit t,?_⟩
  have e : (∑ i, (m*u i+n*v i))≤∑ _ : Fin P, (m*u t+n*v t) := sum_le_sum best
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at e
  exact e

#print axioms Hull.integral
#print axioms Mix.hull
#print axioms from_profiles
end PalletLoading.Support.Sampling.Profile.Three
