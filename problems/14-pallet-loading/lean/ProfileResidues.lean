import SampleTable

/-! Arithmetic for decreasing the common denominator of a combination
of three integer points. If the three remainders add to twice the
denominator, take their three complements. Either way the new weights
add to exactly one denominator. -/

namespace PalletLoading.Support.Sampling.Profile.Three

variable {D p q r α β γ x y z X P : ℕ} {s : ℤ}

def Aligned (D p α : ℕ) (s : ℤ) : Prop :=
  (D:ℤ) ∣ (α:ℤ)-s*p

private theorem reduce_mod (p D : ℕ) : Aligned D p (p%D) 1 := by
  have eq : (D:ℤ)*(p/D:ℕ)+(p%D:ℕ)=(p:ℤ) := by exact_mod_cast Nat.div_add_mod p D
  exact ⟨-((p/D:ℕ):ℤ),by linarith⟩

private theorem complement (p : ℕ) (hd : 0<D) : Aligned D p (D-p%D) (-1) := by
  have eq : (D:ℤ)*(p/D:ℕ)+(p%D:ℕ)=(p:ℤ) := by exact_mod_cast Nat.div_add_mod p D
  refine ⟨1+((p/D:ℕ):ℤ),?_⟩
  rw [Nat.cast_sub (Nat.mod_lt _ hd).le]
  linarith

theorem residues (hd : 0<D) (total : p+q+r=P*D) :
    (D∣p ∧ D∣q ∧ D∣r) ∨
      ∃ (α β γ : ℕ) (s : ℤ), α<D ∧ β<D ∧ γ<D ∧ α+β+γ=D ∧
        Aligned D p α s ∧ Aligned D q β s ∧ Aligned D r γ s := by
  have a := Nat.div_add_mod p D
  have b := Nat.div_add_mod q D
  have c := Nat.div_add_mod r D
  have sum : D ∣ p%D+q%D+r%D := by
    have e : p%D+q%D+r%D=P*D-D*(p/D+q/D+r/D) := by
      rw [mul_add,mul_add]
      omega
    rw [e]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
  have u := Nat.mod_lt p hd
  have v := Nat.mod_lt q hd
  have w := Nat.mod_lt r hd
  obtain ⟨k,value⟩ := sum
  have small : k<3 := by
    apply lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_left D bad
    omega
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with e|e|e <;> subst k
  · left
    rw [mul_zero] at value
    exact ⟨Nat.dvd_of_mod_eq_zero (by omega),Nat.dvd_of_mod_eq_zero (by omega),
      Nat.dvd_of_mod_eq_zero (by omega)⟩
  · right
    rw [mul_one] at value
    exact ⟨_,_,_,_,u,v,w,value,reduce_mod p D,reduce_mod q D,reduce_mod r D⟩
  · right
    exact ⟨D-p%D,D-q%D,D-r%D,-1,by omega,by omega,by omega,by omega,
      complement p hd,complement q hd,complement r hd⟩

theorem aligned_sum (a : Aligned D p α s) (b : Aligned D q β s) (c : Aligned D r γ s)
    (target : p*x+q*y+r*z=D*X) : D ∣ α*x+β*y+γ*z := by
  obtain ⟨i,ei⟩ := a
  obtain ⟨j,ej⟩ := b
  obtain ⟨k,ek⟩ := c
  have h : (p:ℤ)*x+(q:ℤ)*y+(r:ℤ)*z=(D:ℤ)*X := by exact_mod_cast target
  have g : (D:ℤ) ∣ (α:ℤ)*x+(β:ℤ)*y+(γ:ℤ)*z := by
    refine ⟨s*X+i*x+j*y+k*z,?_⟩
    linarith only [congrArg (fun w : ℤ => w*x) ei,congrArg (fun w : ℤ => w*y) ej,
      congrArg (fun w : ℤ => w*z) ek,congrArg (fun w : ℤ => s*w) h]
  exact_mod_cast g

theorem eliminate (a : Aligned D p α s) (b : Aligned D q β s) (le : p*β≤q*α) :
    ∃ u : ℕ, D*u+p*β=q*α := by
  obtain ⟨i,ei⟩ := a
  obtain ⟨j,ej⟩ := b
  have g : (D:ℤ) ∣ (q:ℤ)*α-(p:ℤ)*β := by
    refine ⟨q*i-p*j,?_⟩
    linarith only [congrArg (fun w : ℤ => w*q) ei,congrArg (fun w : ℤ => w*p) ej]
  have h : D∣q*α-p*β := by
    have v : (D:ℤ)∣ ((q*α-p*β:ℕ):ℤ) := by
      rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_mul]
      exact g
    exact_mod_cast v
  obtain ⟨u,e⟩ := h
  exact ⟨u,by omega⟩

def Best (p q r α β γ : ℕ) : Prop := 0<α ∧ p*β≤q*α ∧ p*γ≤r*α

private theorem choose_first (p q r β γ : ℕ) (a : 0<α) :
    Best p q r α β γ ∨ Best q r p β γ α ∨ Best r p q γ α β := by
  rcases le_or_gt (p*β) (q*α) with l|l
  · rcases le_or_gt (p*γ) (r*α) with h|h
    · exact Or.inl ⟨a,l,h⟩
    have pos : 0<γ := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at h; omega)
    refine Or.inr (Or.inr ⟨pos,h.le,?_⟩)
    apply Nat.le_of_mul_le_mul_right _ a
    linarith only [Nat.mul_le_mul_right γ l,Nat.mul_le_mul_right β h.le]
  · have pos : 0<β := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at l; omega)
    rcases le_or_gt (q*γ) (r*β) with h|h
    · exact Or.inr (Or.inl ⟨pos,h,l.le⟩)
    have g : 0<γ := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at h; omega)
    refine Or.inr (Or.inr ⟨g,?_,h.le⟩)
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [Nat.mul_le_mul_right γ l.le,Nat.mul_le_mul_right α h.le]

theorem pivot (p q r : ℕ) (positive : 0<α+β+γ) :
    Best p q r α β γ ∨ Best q r p β γ α ∨ Best r p q γ α β := by
  rcases (show 0<α ∨ 0<β ∨ 0<γ by omega) with a|b|c
  · exact choose_first _ _ _ _ _ a
  · have := choose_first q r p γ α b
    tauto
  · have := choose_first r p q α β c
    tauto

#print axioms residues
#print axioms aligned_sum
#print axioms eliminate
#print axioms pivot
end PalletLoading.Support.Sampling.Profile.Three
