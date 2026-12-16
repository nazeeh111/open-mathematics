import Split

/-! A product with a sign word has the same parity sum on every
residue class. We work with the coefficients in the integral Laurent
ring, also when the modulus in the determinant is composite. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


def residue (n : ℕ) (r : ℤ) : R →+ ℤ where
  toFun x := x.sum (fun i a => if i%(n:ℤ)=r then a else 0)
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (by simp)
    (by intro i a b;split <;> simp)

def total : R →+ ℤ where
  toFun x := x.sum (fun _ a => a)
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (by simp) (by simp)

abbrev atom (i a : ℤ) : R := AddMonoidAlgebra.single i a

lemma atom_at (i a j : ℤ) : atom i a j=if i=j then a else 0 :=
  AddMonoidAlgebra.single_apply

lemma flip_atom (i a : ℤ) : rev (atom i a)=atom (-i) a := by
  ext j; rw [rev_apply,atom_at,atom_at]
  split <;> split <;> first | rfl | omega

@[simp] theorem residue_at (n : ℕ) (r i a : ℤ) :
    residue n r (atom i a)=if i%(n:ℤ)=r then a else 0 := by
  exact Finsupp.sum_single_index (a:=i) (b:=a) (h:=fun j v => if j%(n:ℤ)=r then v else 0) (by simp)

@[simp] theorem total_at (i a : ℤ) : total (atom i a)=a := by
  exact Finsupp.sum_single_index (a:=i) (b:=a) (h:=fun _ v => v) rfl

theorem total_parity (a : R) : total a%2=energy a%2 := by
  rw [at_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  change ((∑ i ∈ a.support,a i) - _) %2 = 0
  rw [← sum_sub_distrib]
  apply Int.emod_eq_zero_of_dvd
  refine dvd_sum fun i _ => ?_
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod,Int.mul_emod]
  have : a i %2=0 ∨ a i %2=1 := by omega
  rcases this with h|h <;> rw [h] <;> decide

theorem residue_scalar (n d : ℕ) (r : ℤ) (x : R) :
    residue n r ((d:R)*x)=d*residue n r x := by
  rw [←nsmul_eq_mul, map_nsmul,nsmul_eq_mul]

theorem residue_atom (x : R) (n : ℕ) (r i a : ℤ) :
    residue n (r%(n:ℤ)) (x * atom i a)= a*residue n ((r-i)%(n:ℤ)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,mul_add]
  | single j b =>
    change residue n _ (atom j b*atom i a)= a*residue n _ (atom j b)
    rw [AddMonoidAlgebra.single_mul_single]
    change residue n _ (atom (j+i) (b*a))=a*residue n _ (atom j b)
    simp only [residue_at, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show j+i-r=j-(r-i) by omega]
    split <;> ring

theorem residue_rev (x : R) (n : ℕ) (r : ℤ) :
    residue n (r%(n:ℤ)) (rev x)=residue n ((-r)%(n:ℤ)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | single j b =>
    change residue n _ (rev (atom j b))=residue n _ (atom j b)
    simp only [flip_atom,residue_at,Int.emod_eq_emod_iff_emod_sub_eq_zero,
        show -j-r= -(j- -r) by omega]
    simp only [← Int.dvd_iff_emod_eq_zero, dvd_neg]

def balanced (n : ℕ) (x : R) : Prop := ∀ r : ℤ, residue n (r%(n:ℤ)) x % 2=1

lemma rev_balanced {n : ℕ} {x : R} (h : balanced n x) : balanced n (rev x) := by
  intro r; rw [residue_rev];exact h _

theorem word_balanced {n : ℕ} (hn : 0<n) {x : Golay.Row}
    (hx : Golay.binary n x) : balanced n (word n x) := by
  intro r
  let j:=r%(n:ℤ)
  have mj : j∈sites n := mem_sites.mpr
    ⟨Int.emod_nonneg r (by omega),Int.emod_lt_of_pos r (by omega)⟩
  change (∑ i ∈ (word n x).support, if i%(n:ℤ)=j then word n x i else 0) % 2 = 1
  rw [(binary_word hx).2,sum_eq_single_of_mem j mj]
  · have b:=mem_sites.mp mj
    rw [Int.emod_eq_of_lt b.1 b.2,if_pos rfl,word_at,if_pos mj]
    have := hx j.toNat (by omega)
    omega
  · intro i mi ne
    have b:=mem_sites.mp mi
    rw [Int.emod_eq_of_lt b.1 b.2,if_neg ne]

theorem residue_product {n : ℕ} {x : R} (hx : balanced n x)
    (a : R) (r : ℤ) :
    residue n (r%(n:ℤ)) (x*a)%2=total a%2 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [mul_add,map_add,map_add];omega
  | single i b =>
    change residue n _ (x*atom i b)%2=total (atom i b)%2
    rw [residue_atom,total_at,Int.mul_emod,hx,mul_one,Int.emod_emod]

theorem many {n : ℕ} (x : R) (h : balanced n x) :
    n ≤ x.support.card := by
  have sub : sites n ⊆ x.support.image (fun i => i%(n:ℤ)) := by
    intro r mr
    by_contra bad
    have z : residue n r x=0 := by
      change (∑ i ∈ x.support, if i%(n:ℤ)=r then x i else 0)=0
      refine sum_eq_zero fun i hi => if_neg ?_
      exact fun e => bad (mem_image.mpr ⟨i,hi,e⟩)
    have u:=h r
    have t:=mem_sites.mp mr
    rw [Int.emod_eq_of_lt t.1 t.2,z] at u
    contradiction
  simpa using (card_le_card sub).trans card_image_le

#print axioms many
#print axioms residue_product
end
end GolayShort
