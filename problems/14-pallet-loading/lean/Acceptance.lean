import SmallWaste

/- The acceptance statement spells out the coordinates, the two orientations,
the size, the uniqueness promise and the parameters, independently of the
names chosen for the intermediate predicates. -/
namespace PalletLoading.Acceptance

def layouts (A B a b k : ℕ) : Prop :=
  ∃ t r u v w z d e : ℕ,
    t>0 ∧ r>0 ∧ u*a=w*b+d ∧ z*a=v*b+e ∧
    A=t*(u*a)+r*(w*b) ∧ B=r*(z*a)+t*(v*b) ∧ k=r*t*d*e

theorem check_array (A B a b n k : ℕ) (hn : 0<n) (hne : a ≠ b)
    (hu : ∀ i j i' j' : ℕ, B=a*i+b*j → B=a*i'+b*j' → i=i' ∧ j=j')
    (hv : ∀ i j i' j' : ℕ, A=a*i+b*j → A=a*i'+b*j' → i=i' ∧ j=j')
    (area : A*B=n*(a*b)+k) (hp : 0<k) (ha : k<a) (hb : k<b) :
    (∃ w h : Fin n → ℤ,
      (∀ i, (w i=a ∧ h i=b) ∨ (w i=b ∧ h i=a)) ∧
      ∃ x y : Fin n → ℝ,
        (∀ i, (0:ℝ) ≤ x i ∧ 0 ≤ y i ∧ x i+(w i:ℝ) ≤ (↑(A:ℤ):ℝ) ∧
          y i+(h i:ℝ) ≤ (↑(B:ℤ):ℝ)) ∧
        (∀ i j, i ≠ j → x i+(w i:ℝ) ≤ x j ∨ x j+(w j:ℝ) ≤ x i ∨
          y i+(h i:ℝ) ≤ y j ∨ y j+(h j:ℝ) ≤ y i)) ↔
       layouts A B a b k ∨ layouts A B b a k := by
  have goal := Lines.small_iff hn hne hu hv area hp ha hb
  simpa only [RealPacks,Fits,Int.cast_zero,layouts,Lines.Pattern] using goal

example : RealPacks 5 5 3 2 4 :=
  Cyclic.cyclic_real 1 1 1 1 1 1 3 2 1 1 rfl rfl

#print axioms check_array
#print axioms Lines.three_in_five_by_four

end PalletLoading.Acceptance
