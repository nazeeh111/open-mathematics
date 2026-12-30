import Markers
namespace Strips

example : ∀ u v : Int, ∃ i x y : Int, Represents 105 15 7 u v i x y := by
  intro u v
  obtain ⟨i,x,y,h,_⟩ := signedCover 15 7
    (by decide) (by decide) (by decide) u v
  exact ⟨i,x,y,h⟩

/-- An independent restatement, expanded down to the paper inequalities.
The hypotheses describe a single arbitrary ordered coprime factorization. -/
example (d e : Nat) (odd : d*e%2 = 1) (large : 1<d*e) (cop : d.gcd e = 1)
    (u v : Int) :
    (∃ i x y : Int, (i = 0 ∨ i = 3*((d:Int)*e)) ∧
      (Piece ((d:Int)*e) x y ∨ Piece ((d:Int)*e) (-x) (-y)) ∧
      6*(d:Int) ∣ u - (x+i) ∧ 4*(e:Int) ∣ v-y) ↔
    ¬(3*(d:Int) ∣ u ∧ 2*(e:Int) ∣ v) :=
  (actualCover d e odd large cop u v).1

-- Both corners and ordinary residues are exercised.
example : ¬∃ i x y, Hit 105 15 7 45 14 i x y := by
  intro h
  have a := (actualCover 15 7 (by decide) (by decide) (by decide) 45 14).1.mp h
  exact a ⟨⟨1,rfl⟩,⟨1,rfl⟩⟩

example : ∃ i x y, Hit 1155 11 105 1 0 i x y := by
  apply (actualCover 11 105 (by decide) (by decide) (by decide) 1 0).1.mpr
  intro h
  obtain ⟨k,hk⟩ := h.1
  change (1 : Int) = 33*k at hk
  omega

#print axioms actualCover
#print axioms partition
#print axioms disjoint
#print axioms unique
#print axioms existence
#print axioms signedCover
end Strips
