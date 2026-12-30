import FifteenExact

/-! Count the false sampled splits and the genuine splits that need
a non-guillotine construction. Each pair is (horizontal,vertical). -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Finset Progression

def errors (g : ℕ) :=
  insert (12*g-5,5) ((range g).image fun q => (12*g-9*q-3,10*q+3))

def crossings (g : ℕ) :=
  (range (g-1)).image fun i => (12*g-9*(i+1)-5,10*(i+1)+5)

variable {g k l : ℕ}

theorem errors_iff (hg : 0<g) :
    (k,l) ∈ errors g ↔ Sampled g k l ∧ ¬RealSplit (15*g) 13 3 5 k l := by
  obtain ⟨q,j,hj,eq⟩ : ∃ q j : ℕ, j<10 ∧ l=10*q+j :=
    ⟨l/10,l%10,by omega,(Nat.div_add_mod l 10).symm⟩
  subst l
  rw [missed hg hj]
  simp only [errors,mem_insert,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro (⟨h,v⟩|⟨i,hi,h,v⟩)
    · have e : j=5 := by omega
      subst j
      rw [show debt 5=5 by rfl]
      omega
    · have e : j=3 := by omega
      subst j
      rw [show debt 3=3 by rfl]
      omega
  · rintro ⟨lt,h,e|⟨e,z⟩⟩
    · subst j
      rw [show debt 3=3 by rfl] at h
      exact Or.inr ⟨q,lt,by omega,rfl⟩
    · subst j
      rw [show debt 5=5 by rfl] at h
      exact Or.inl ⟨by omega,by omega⟩

theorem crossings_iff (hg : 0<g) :
    (k,l) ∈ crossings g ↔
      RealSplit (15*g) 13 3 5 k l ∧ ¬Guillotine (15*g) 13 3 5 k l := by
  obtain ⟨q,j,hj,eq⟩ : ∃ q j : ℕ, j<10 ∧ l=10*q+j :=
    ⟨l/10,l%10,by omega,(Nat.div_add_mod l 10).symm⟩
  subst l
  rw [forced hg hj]
  simp only [crossings,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,h,v⟩
    omega
  · rintro ⟨pos,lt,e,h⟩
    exact ⟨q-1,by omega,by omega,by omega⟩

theorem counts (g : ℕ) : (errors g).card=g+1 ∧ (crossings g).card=g-1 := by
  constructor
  · have dis : (12*g-5,5) ∉ ((range g).image fun q => (12*g-9*q-3,10*q+3)) := by
      simp only [mem_image,mem_range,Prod.mk.injEq]
      rintro ⟨i,_,_,bad⟩
      omega
    rw [errors,card_insert_of_not_mem dis,card_image_of_injOn,card_range]
    intro i _ j _ e
    simp only [Prod.mk.injEq] at e
    omega
  · unfold crossings
    rw [card_image_of_injOn,card_range]
    intro i _ j _ e
    simp only [Prod.mk.injEq] at e
    omega

theorem first_cross :
    RealSplit 30 13 3 5 10 15 ∧ ¬Guillotine 30 13 3 5 10 15 := by
  exact (crossings_iff (g:=2) (k:=10) (l:=15) (by decide)).mp (by decide)

#print axioms errors_iff
#print axioms crossings_iff
#print axioms counts
#print axioms first_cross
end PalletLoading.Support.Sampling.Profile.Fifteen
