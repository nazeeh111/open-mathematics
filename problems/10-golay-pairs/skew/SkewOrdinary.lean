import SkewBound

/-! Ordinary positive lags, skew reflection and the weight-four normal form. -/
open GolayDivision Finset
open scoped Pointwise
namespace GolaySkew
noncomputable section
set_option maxHeartbeats 5000000
set_option Elab.async false

/-- Rows are finitely supported functions on the integers, zero off support.
Every positive lag is taken on its own. -/
def ordinary (x y : R) : Prop := ∀ k : ℤ, 0<k →
    (∑ i ∈ x.support, x i*x (k+i))+(∑ i ∈ y.support, y i*y (k+i))=0

lemma ordinary_gram {x y : R} (ho : ordinary x y)
    (hx : ternary x) (hy : ternary y) :
    x*rev x+y*rev y=((x.support.card+y.support.card:ℕ):R) := by
  have pos (k : ℤ) (hp : 0<k) : (x*rev x+y*rev y) k = 0 := by
    rw [Finsupp.add_apply,mul_comm x,mul_comm y,revDot,revDot]
    exact ho k hp
  ext k
  by_cases eq : k=0
  · subst k
    rw [eval_nat]
    change energy x+energy y=_
    rw [energy_sign hx,energy_sign hy,Nat.cast_add]
  rw [AddMonoidAlgebra.natCast_def,Finsupp.single_eq_of_ne (Ne.symm eq)]
  rcases lt_or_gt_of_ne eq with hn | hp
  · have p:=pos (-k) (by omega)
    rw [←rev_apply,map_add,map_mul,map_mul,double_rev,double_rev,mul_comm (rev x),mul_comm (rev y)] at p
    exact p
  · exact pos k hp

def twoSites (x y : R) : Prop := ∃ i j d : ℤ, 0<d ∧
  x.support={i,i+d} ∧ y.support={j,j+d} ∧ x (i+d)= -x i ∧ y (j+d)=y j

lemma positive_gap {x : R} {t : ℤ} (hs : skew t x) (hne : x≠0) (hx : ternary x) :
    ∃ i d : ℤ, 0<d ∧ i ∈ x.support ∧ i+d ∈ x.support ∧ x (i+d)= -x i ∧
      (rev x*x) d= -1 := by
  let a:=Finsupp.support_nonempty_iff.mpr hne
  let i := x.support.min' a
  have hi : i∈x.support := min'_mem _ a
  have ineq : ∀ k ∈ x.support, i≤k := fun k hk => min'_le _ k hk
  have reflect (k : ℤ) (hk : k ∈ x.support) : t-k ∈ x.support :=
    Finsupp.mem_support_iff.mpr (fun z => (Finsupp.mem_support_iff.mp hk)
      ((hs k).trans (by rw [z,neg_zero])))
  let j:=t-i
  have hj : j∈x.support := reflect i hi
  have low : i≤j := ineq j hj
  have opposite : x j= -x i := by
    rw [hs i,neg_neg]
  have ni:=Finsupp.mem_support_iff.mp hi
  have lt : i<j := by
    by_contra h
    rw [le_antisymm (le_of_not_gt h) low] at opposite
    omega
  have nz : -i ∈ (rev x).support := by simpa using ni
  have only : UniqueAdd (rev x).support x.support (-i) j := by
    intro u v hu hv he
    have t1 := ineq (-u) (by simpa using hu)
    have t2 := ineq _ (reflect v hv)
    unfold j at *
    omega
  refine ⟨i,j-i,by omega,hi,?_,?_,?_⟩
  · rw [show i+(j-i)=j by omega]; assumption
  · rw [show i+(j-i)=j by omega]; assumption
  rw [show j-i= -i+j by omega,AddMonoidAlgebra.mul_apply_add_eq_mul_of_uniqueAdd only,
    rev_apply,neg_neg,opposite]
  rcases hx i with h|h|h
  · rw [h]; norm_num
  · contradiction
  · rw [h]; norm_num

lemma two_sites_of_bound {x y : R} {t : ℤ} (hx : ternary x) (hy : ternary y)
    (ho : ordinary x y) (hs : skew t x) (hne : x≠0)
    (small : x.support.card + y.support.card ≤ 4) : twoSites x y := by
  obtain ⟨i,d,hd,hi,hid,neg,hcorr⟩:=positive_gap hs hne hx
  have k:=ho d hd
  rw [←revDot,←revDot,hcorr] at k
  have ky : (rev y*y) d=1 := by omega
  have ds : d∈(rev y).support+y.support := by
    apply AddMonoidAlgebra.support_mul
    rw [Finsupp.mem_support_iff,ky]; decide
  obtain ⟨p,hp,q,hq,eq⟩:=mem_add.mp ds
  let j:= -p
  have hj : j∈y.support := by simpa [j] using hp
  have hqj : q=j+d := by unfold j; omega
  subst q
  have subX : ({i,i+d} : Finset ℤ) ⊆ x.support := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hid)
  have subY : ({j,j+d} : Finset ℤ) ⊆ y.support := Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hq)
  have size (v : ℤ) : ({v,v+d} : Finset ℤ).card=2 := card_pair (by omega)
  have lx := card_le_card subX
  have ly := card_le_card subY
  rw [size] at lx ly
  have xeq : x.support={i,i+d} := (eq_of_subset_of_card_le subX (by rw [size]; omega)).symm
  have yeq : y.support={j,j+d} := (eq_of_subset_of_card_le subY (by rw [size]; omega)).symm
  refine ⟨i,j,d,hd,xeq,yeq,neg,?_⟩
  have only : UniqueAdd (rev y).support y.support (-j) (j+d) := by
    intro u v hu hv he
    have t1 : -u∈y.support := by simpa using hu
    rw [yeq,mem_insert,mem_singleton] at t1 hv
    omega
  have z:=AddMonoidAlgebra.mul_apply_add_eq_mul_of_uniqueAdd (f:=rev y) (g:=y) only
  rw [show -j+(j+d)=d by omega,ky,rev_apply,neg_neg] at z
  rcases hy j with e|e|e <;> rw [e] at z ⊢ <;> simp at z <;> omega

#print axioms positive_gap
#print axioms two_sites_of_bound
end
end GolaySkew
