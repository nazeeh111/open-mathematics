import SupportInvariant
import Realization

/-! Infinitely many distinct nontrivial classes. The three occupied
sites are 0,k,3k, and k>0. The reciprocal is coprime to the row. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section


def tri (k : ℤ) : B := 1+z k+z (3*k)

lemma tri_ne {k : ℤ} (p : 0<k) : tri k≠0 := by
  have t : tri k 0=1 := by
    rw [tri,add_at,add_at,←z_zero,z_apply,z_apply,z_apply,
      if_pos rfl,if_neg (show k≠0 by omega),if_neg (show 3*k≠0 by omega),
      add_zero,add_zero]
  intro h
  rw [h] at t
  exact zero_ne_one t

lemma tri_shape {k : ℤ} (p : 0<k) (i : ℤ) :
    tri k i≠0 ↔ i=0 ∨ i=k ∨ i=3*k := by
  rw [tri,add_at,add_at,←z_zero,z_apply,z_apply,z_apply]
  by_cases e : i=0
  · rw [if_pos e.symm,if_neg (show k≠i by omega),if_neg (show 3*k≠i by omega)]
    simp [e]
  by_cases u : i=k
  · rw [if_neg (Ne.symm e),if_pos u.symm,if_neg (show 3*k≠i by omega)]
    simp [u]
  by_cases v : i=3*k
  · rw [if_neg (Ne.symm e),if_neg (Ne.symm u),if_pos v.symm]
    simp [v]
  rw [if_neg (Ne.symm e),if_neg (Ne.symm u),if_neg (Ne.symm v)]
  simp [e,u,v]

lemma tri_reduced (k : ℤ) : reduced (tri k) := by
  -- In F2[T], f=1+T+T^3, g=1+T^2+T^3.
  refine ⟨z k, z (3*k)*(1+z k),?_⟩
  simp only [tri,map_add,map_one,flip_z,mul_add,add_mul,z_mul,one_mul,mul_one]
  simp only [show k+k=2*k by omega,show 3*k+k=4*k by omega,
    show -k+3*k=2*k by omega,show -k+4*k=3*k by omega,
    show -(3*k)+3*k=0 by omega,show -(3*k)+4*k=k by omega,z_zero]
  calc
    _ = 1+((z k+z k)+(z (2*k)+z (2*k))+(z (3*k)+z (3*k))+(z (4*k)+z (4*k))) := by ring
    _ = _ := by simp only [self_sum,zero_add,add_zero]

lemma tri_shift {k l : ℤ} (hk : 0<k) (hl : 0<l) (i : ℤ)
    (q : tri l = z i*tri k) : l=k := by
  have a (j : ℤ) : (j=0 ∨ j=l ∨ j=3*l) ↔ (-i+j=0 ∨ -i+j=k ∨ -i+j=3*k) := by
    rw [←tri_shape hl,←tri_shape hk,q,z_left]
  have b:=a 0
  have c:=a i
  have d:=a (i+3*k)
  have e:=a (3*l)
  omega

lemma tri_no_turn {k l : ℤ} (hk : 0<k) (hl : 0<l) (i : ℤ) :
    tri l ≠ z i*flip (tri k) := by
  intro q
  have a (j : ℤ) : (j=0 ∨ j=l ∨ j=3*l) ↔
      (-(-i+j)=0 ∨ -(-i+j)=k ∨ -(-i+j)=3*k) := by
    rw [←tri_shape hl,←tri_shape hk,q,z_left,flip_apply]
  have b:=a 0
  have c:=a i
  have d:=a (i-3*k)
  have e:=a (3*l)
  have f:=a l
  omega

def exampleLine (k : ℤ) (h : 0<k) := fromSupport _ (tri_ne h)

theorem nonbasic {k : ℤ} (h : 0<k) : ¬(exampleLine k h).basic := by
  rintro ⟨i,e⟩
  exact tri_no_turn h h i e

theorem distinct {k l : ℤ} (hk : 0<k) (hl : 0<l)
    (e : (exampleLine k hk).isometric (exampleLine l hl)) : k=l := by
  obtain ⟨i,t|t⟩:=(relates _ _ (tri_reduced k) (tri_reduced l)).mp e
  · exact (tri_shift hk hl i t).symm
  · exact (tri_no_turn hk hl i t).elim

#print axioms nonbasic
#print axioms distinct

end
end GolayNeighbour
