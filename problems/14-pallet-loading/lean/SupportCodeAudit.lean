import SupportCode
import SupportInfimum
import SupportObstruction

/-! Apply the one-number checker to both sizes either side of each
threshold and to the known gap. A one-cell board demonstrates why
one extra unit is needed without the fitting hypothesis. -/

namespace PalletLoading.Support.CodeAudit
open AxisChange

theorem uniform (W H a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    (∃ c : ℕ, c<2^(2+6*((W*H+1).log2+1)) ∧ Code.check W H a b n c=true) ↔
    ¬∃ k l : ℕ, k+l=n ∧
      ∀ X Y u v r s m : ℕ, 0<m →
        (∀ i j : ℕ, i*a+j*b≤W → i*u+j*v≤X) →
        (∀ i j : ℕ, i*a+j*b≤H → i*r+j*s≤Y) →
        (m∣v ∨ m∣r) → (m∣u ∨ m∣s) →
        k*(v*r)+l*(u*s)+min (X%m*(Y%m)) ((m-X%m)*(m-Y%m)) ≤ X*Y := by
  constructor
  · rintro ⟨c,_,yes⟩
    exact (Code.check_iff ha hb).mp ⟨c,yes⟩
  intro h
  obtain ⟨c,yes⟩ := (Code.check_iff ha hb).mpr h
  exact ⟨c,Code.bits yes,yes⟩

theorem both_fit (W H a b n c : ℕ) (hw : max a b≤W) (hh : max a b≤H)
    (yes : Code.check W H a b n c=true) :
    c<4*(W*H)^6 ∧ ¬RealPacks W H a b n := by
  have g := Code.limit yes
  rw [fieldLimit,if_pos (le_min hw hh)] at g
  exact ⟨g,Code.sound yes⟩

example : Code.check 164 135 7 23 136 202158649349319745072389 = false ∧
    Code.check 164 135 7 23 137 202158649349319745072389 = true := by decide

example : Code.check 39 15 4 5 27 0 = false ∧
    Code.check 39 15 4 5 28 0 = true := by decide

example : Code.check 14 13 3 4 14 2010105594591 = false ∧
    Code.check 14 13 3 4 15 2010105594591 = true := by decide

example : Code.check 1189 841 37 26 1038 1999440064818036043780978361523211233 = false ∧
    Code.check 1189 841 37 26 1039 1999440064818036043780978361523211233 = true := by decide

example : Code.check 1 1 1 2 1 66 = true ∧ Code.check 1 1 1 2 1 256 = false := by decide

private theorem unit_only (p : Probe) (positive : p.Positive) (tiny : p.Short 1) :
    p=⟨1,1,1,1,1⟩ := by
  obtain ⟨u,v,r,s,m⟩ := p
  change 0<u ∧ 0<v ∧ 0<r ∧ 0<s ∧ 0<m at positive
  change u≤1 ∧ v≤1 ∧ r≤1 ∧ s≤1 ∧ m≤1 at tiny
  rw [show u=1 by omega,show v=1 by omega,show r=1 by omega,
      show s=1 by omega,show m=1 by omega]

theorem extra_unit :
    (∃ c, Code.check 1 1 1 2 1 c=true) ∧
    ¬∃ p q : Probe, p.Positive ∧ q.Positive ∧ p.Short 1 ∧ q.Short 1 ∧
      verify 1 1 1 2 1 p q=true := by
  refine ⟨⟨66,by decide⟩,?_⟩
  rintro ⟨p,q,hp,hq,sp,sq,yes⟩
  rw [unit_only p hp sp,unit_only q hq sq] at yes
  exact absurd yes (by decide)

theorem gap : ¬RealPacks 24 22 3 5 35 ∧ ¬∃ c, Code.check 24 22 3 5 35 c=true := by
  refine ⟨Gap.no_35,?_⟩
  intro h
  exact (Code.check_iff (by decide) (by decide)).mp h ⟨20,15,rfl,Gap.admitted⟩

#print axioms uniform
#print axioms both_fit
#print axioms extra_unit
#print axioms gap
end PalletLoading.Support.CodeAudit
