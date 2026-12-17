import Projection

/-! The unwrapped binary equations imply the full-modulus concentration
statement. For modulus seventeen the only alternative has energy 17
or 34. No assumption about the outcome of a finite search is used. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

variable {n d e : ℕ} {x y : Golay.Row}

def direction (G : Data d e) (h s : ℤ) :=
  ∃ P Q, starter P ∧ oneClass h 0 P ∧ oneClass h s Q ∧
    GolayDual.congr d G.C G.E P Q

theorem full (G : Data d 1) {h s : ℤ} (dir : direction G h s) :
    concentrated h s G.a G.b := by
  obtain ⟨_,_,hp,p,q,f⟩:=dir
  rcases dichotomy G hp p q f with l|⟨u,v,r,pos,bnd⟩
  · exact l
  obtain ⟨a,b,g⟩:=(G.first_side u v).mp r
  have eq:=G.mass_eq g
  have hd : 0 < (d:ℤ) := by have:=G.pd; omega
  rw [Nat.cast_one,one_mul] at eq
  rw [Nat.cast_one,mul_one] at bnd
  have one : 1≤mass (G.t*a) b := by
    by_contra! h
    have z:=mass_nonneg (G.t*a) b
    rw [show mass (G.t*a) b=0 by omega,mul_zero] at eq
    omega
  have j:=mul_le_mul_of_nonneg_left one hd.le
  rw [mul_one,←eq] at j
  omega

theorem full_binary (len : n=2*d) (pd : 0<d)
    (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) :
    ∃ (u : ℤ) (G : Data d 1), (u=1 ∨ u= -1) ∧ Endpoints n x y u G ∧
      ∀ h s, direction G h s → concentrated h s G.a G.b := by
  obtain ⟨u,G,hu,E⟩:=original (e:=1) (by rw [mul_one]; exact len) pd
      (by decide) hx hy hc
  exact ⟨u,G,hu,E,fun _ _ dir => full G dir⟩

theorem at_seventeen (hx : Golay.binary 170 x) (hy : Golay.binary 170 y)
    (hc : Golay.complementary 170 x y) :
    ∃ (u : ℤ) (G : Data 17 5), (u=1 ∨ u= -1) ∧ Endpoints 170 x y u G ∧
      ∀ h s, direction G h s → concentrated h s G.a G.b ∨
       ∃ a b, GolayDual.congr 17 G.C G.E a b ∧ (mass a b=17 ∨ mass a b=34) := by
  obtain ⟨u,G,hu,E⟩:=original (d:=17) (e:=5) (by decide) (by decide)
      (by decide) hx hy hc
  refine ⟨u,G,hu,E,?_⟩
  rintro h s ⟨P,Q,hp,p,q,f⟩
  rcases dichotomy G hp p q f with l|⟨a,b,r,pos,bnd⟩
  · exact Or.inl l
  obtain ⟨c,d,sol⟩:=(G.first_side a b).mp r
  have := G.mass_eq sol
  exact Or.inr ⟨a,b,r,by omega⟩

#print axioms full_binary
#print axioms at_seventeen
end
end GolaySpacing
