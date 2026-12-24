import TripChannels

/-! CRT coordinates and the three-sign alphabet. -/
namespace Legendre.Trip
open Finset Eis
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev X := ZMod 333
abbrev N := ZMod 9
abbrev M := ZMod 3
abbrev SignWord := X → ℤ
def crt : X ≃+* N × C := ZMod.chineseRemainder (by decide : Nat.Coprime 9 37)
def loc (i : N) (j : C) : X := crt.symm (i,j)
@[simp] theorem coords (i : N) (j : C) : crt (loc i j) = (i,j) :=
  crt.apply_symm_apply (i,j)
theorem loc_add (i k : N) (j l : C) :
    loc (i+k) (j+l) = loc i j + loc k l := by
  apply crt.injective
  rw [map_add,coords,coords,coords]
  rfl
@[simp] theorem loc_zero (i : N) (j : C) :
    loc i j = 0 ↔ i=0 ∧ j=0 := by
  constructor
  · intro h
    have r := congrArg crt h
    rw [coords,map_zero] at r
    exact Prod.mk.inj r
  · rintro ⟨rfl,rfl⟩
    exact map_zero crt.symm
theorem loc111 (i : N) (j : C) : loc (i+3) j = loc i j + 111 := by
  have h : loc 3 0 = 111 := by
    apply crt.injective
    rw [coords,map_ofNat]
    exact Prod.ext (by decide) (by decide)
  rw [← h,← loc_add, add_zero]

def tag : X →+* M := ZMod.castHom (by decide : 3 ∣ 333) M
def cls : N →+* M := ZMod.castHom (by decide : 3 ∣ 9) M

theorem tag_loc (i : N) (j : C) : tag (loc i j) = cls i := by
  have t (x : X) : tag x = cls (crt x).1 := by
    have h : (x.val:X)=x := ZMod.natCast_zmod_val x
    nth_rw 1 [← h]
    rw [map_natCast]
    have z : (crt x).1 = (x.val:N) := by
      have g := congrArg (fun y : X => (crt y).1) h
      dsimp only at g
      rw [map_natCast] at g
      exact g.symm
    rw [z,map_natCast]
  rw [t,coords]

def raw (a b c : ℤ) : I := ⟨a-c,b-c⟩
def half (a b c : ℤ) : I := ⟨(a-c)/2,(b-c)/2⟩
def signs (w : SignWord) := ∀ i, w i=1 ∨ w i= -1

theorem letters {x y z : ℤ}
    (a : x=1 ∨ x= -1) (b : y=1 ∨ y= -1) (c : z=1 ∨ z= -1) :
    Alphabet (half x y z) ∧ raw x y z=2*half x y z := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    unfold Alphabet <;> decide

def tri (w : SignWord) (i : N) (j : C) :=
  raw (w (loc i j)) (w (loc (i+3) j)) (w (loc (i+6) j))
def part (w : SignWord) (i : N) : R :=
  encode fun j => half (w (loc i j)) (w (loc (i+3) j)) (w (loc (i+6) j))
theorem word_ok {w : SignWord} (hw : signs w) (i : N) : Allowed (part w i) := by
  intro j
  rw [part,encode_apply]
  exact (letters (hw _) (hw _) (hw _)).1
theorem tri_half {w : SignWord} (hw : signs w) (i : N) (j : C) :
    tri w i j=2*part w i j := by
  rw [tri,part,encode_apply]
  exact (letters (hw _) (hw _) (hw _)).2

def ConstantOn (w : SignWord) (k : M) : Prop :=
  ∀ i, tag i=k → w i=w (i+111)

theorem vanish {w : SignWord} (r : N) (h : ConstantOn w (cls r)) (j : C) :
    tri w r j=0 := by
  have v := h (loc r j) (tag_loc r j)
  have q := h (loc (r+3) j) (by rw [tag_loc,map_add,map_ofNat,show (3:M)=0 by decide,add_zero])
  rw [← loc111] at v q
  rw [add_assoc,show (3:N)+3=6 by decide] at q
  rw [tri,v,q]
  ext <;> simp [raw]

theorem agree {a b : SignWord} {r : N} (ha : signs a) (hb : signs b)
    (h : ConstantOn (a-b) (cls r)) : part a r=part b r := by
  apply nat_cancel 2 (by decide)
  ext j : 1
  rw [coeff_smul,coeff_smul]
  change (2:I)*_=(2:I)*_
  rw [← tri_half ha,← tri_half hb]
  have t := vanish r h j
  apply sub_eq_zero.mp
  have u : tri a r j - tri b r j = tri (a-b) r j := by
    ext <;> simp [tri,raw] <;> ring
  exact u.trans t

theorem oppose {a b : SignWord} {r : N} (ha : signs a) (hb : signs b)
    (h : ConstantOn (a+b) (cls r)) : part b r= -part a r := by
  apply nat_cancel 2 (by decide)
  ext j : 1
  rw [coeff_smul,coeff_smul,coeff_neg,mul_neg]
  change (2:I)*_= -( (2:I)*_ )
  rw [← tri_half hb,← tri_half ha]
  have t := vanish r h j
  have u : tri b r j + tri a r j = tri (a+b) r j := by
    ext <;> simp [tri,raw] <;> ring
  exact eq_neg_of_add_eq_zero_left (u.trans t)

end
end Legendre.Trip
