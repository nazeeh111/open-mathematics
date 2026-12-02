import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Defs

/-! Finite Laurent supports and norm multiplicativity for ternary products. -/
namespace TernaryProductLaurent
open scoped Pointwise
open Finset
abbrev R := AddMonoidAlgebra ℤ ℤ

noncomputable def rev : R →+* R :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (-AddMonoidHom.id ℤ)

@[simp] theorem rev_apply (a : R) (i : ℤ) : rev a i = a (-i) := by
  have h := Finsupp.mapDomain_apply (f := fun j : ℤ => -j) neg_injective a (-i)
  simpa [rev,AddMonoidAlgebra.mapDomainRingHom] using h

@[simp] theorem double_rev (a : R) : rev (rev a)=a := by
  ext i; simp

def ternary (a : R) : Prop := ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1

private theorem energy0 (a : R) (ha : ternary a) : (a * rev a) 0 = a.support.card := by
  classical
  rw [AddMonoidAlgebra.mul_apply,Finsupp.sum]
  have each (i : ℤ) (hi : i ∈ a.support) :
      (rev a).sum (fun j q => if i+j=0 then a i*q else 0) = 1 := by
    rw [Finsupp.sum,Finset.sum_eq_single (-i)]
    · have hn := Finsupp.mem_support_iff.mp hi
      rcases ha i with h|h|h <;> simp_all
    · intro j _ hj
      simp [show i+j≠0 by omega]
    · intro h
      have : -i ∈ (rev a).support := by simpa using hi
      exact False.elim (h this)
  exact (Finset.sum_congr rfl each).trans (by simp)

noncomputable def first (u v e f : R) : R := u*e-rev v*f
noncomputable def second (u v e f : R) : R := v*e+rev u*f

theorem normProduct (u v e f : R) :
    first u v e f * rev (first u v e f) + second u v e f * rev (second u v e f) =
      (u*rev u+v*rev v)*(e*rev e+f*rev f) := by
  simp only [first,second,map_sub,map_mul,map_add,double_rev]
  ring



/-- The aperiodic complementary equations at every Laurent exponent. -/
def complementary (a b : R) (w : ℤ) : Prop :=
  a*rev a + b*rev b = AddMonoidAlgebra.single 0 w

private theorem weight_eq {a b : R} {w : ℤ} (ha : ternary a) (hb : ternary b)
    (h : complementary a b w) : w = (a.support.card : ℤ) + b.support.card := by
  have t := congrArg (fun v : R => v 0) h
  change (a*rev a) 0 + (b*rev b) 0 = (Finsupp.single 0 w : R) 0 at t
  simpa only [Finsupp.single_eq_same,energy0 a ha,energy0 b hb] using t.symm

private theorem reverse_support (a : R) : (rev a).support = -a.support := by
  ext k; simp

private theorem first_subset (u v e f : R) :
    (first u v e f).support ⊆ (u.support+e.support) ∪ ((rev v).support+f.support) :=
  (Finsupp.support_sub).trans (Finset.union_subset_union
    (AddMonoidAlgebra.support_mul ..) (AddMonoidAlgebra.support_mul ..))

private theorem second_subset (u v e f : R) :
    (second u v e f).support ⊆ (v.support+e.support) ∪ ((rev u).support+f.support) :=
  (Finsupp.support_add).trans (Finset.union_subset_union
    (AddMonoidAlgebra.support_mul ..) (AddMonoidAlgebra.support_mul ..))

/-- Each exponent has at most one summand representation in the two
listed signed products, including coincidences within each product. -/
def noCollision (a b c d : Finset ℤ) : Prop :=
  Disjoint (a+b) (c+d) ∧
  (((a : Set ℤ) ×ˢ (b : Set ℤ))).InjOn (fun p => p.1+p.2) ∧
  (((c : Set ℤ) ×ˢ (d : Set ℤ))).InjOn (fun p => p.1+p.2)

/-- Every formal term position contributes to the support of the actual signed
output. Counting also forces each Minkowski sum to attain its maximal size
and the two sets of term positions in each row to be disjoint. -/
theorem support_counting {u v e f : R} {w z : ℤ}
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : ternary (first u v e f)) (hy : ternary (second u v e f)) :
    ((first u v e f).support = (u.support+e.support) ∪ ((rev v).support+f.support) ∧
    (second u v e f).support = (v.support+e.support) ∪ ((rev u).support+f.support)) ∧
    (noCollision u.support e.support (rev v).support f.support ∧
     noCollision v.support e.support (rev u).support f.support) := by
  have hout : complementary (first u v e f) (second u v e f) (w*z) := by
    unfold complementary at *
    rw [normProduct,hi,ho,AddMonoidAlgebra.single_mul_single,zero_add]
  have total := weight_eq hx hy hout
  rw [weight_eq hu hv hi,weight_eq he hf ho] at total
  have maxCount :
      u.support.card*e.support.card + v.support.card*f.support.card +
      (v.support.card*e.support.card + u.support.card*f.support.card) =
      (first u v e f).support.card + (second u v e f).support.card := by
    exact_mod_cast (show (u.support.card : ℤ)*e.support.card + v.support.card*f.support.card +
      (v.support.card*e.support.card + u.support.card*f.support.card) =
      ((first u v e f).support.card : ℤ) + (second u v e f).support.card by
        rw [← total]; ring)
  have xs := first_subset u v e f
  have ys := second_subset u v e f
  have xu := Finset.card_union_le (u.support+e.support) ((rev v).support+f.support)
  have yu := Finset.card_union_le (v.support+e.support) ((rev u).support+f.support)
  have uc := @Finset.card_add_le ℤ _ _ u.support e.support
  have vd := @Finset.card_add_le ℤ _ _ (rev v).support f.support
  have vc := @Finset.card_add_le ℤ _ _ v.support e.support
  have ud := @Finset.card_add_le ℤ _ _ (rev u).support f.support
  have revCard (p : R) : (rev p).support.card = p.support.card := by simp [reverse_support]
  rw [revCard] at vd ud
  have xle := Finset.card_le_card xs
  have yle := Finset.card_le_card ys
  refine ⟨⟨Finset.eq_of_subset_of_card_le xs (by omega),
    Finset.eq_of_subset_of_card_le ys (by omega)⟩, ?_, ?_⟩
  · refine ⟨Finset.card_union_eq_card_add_card.mp (by omega),
      Finset.card_add_iff.mp (by omega), Finset.card_add_iff.mp ?_⟩
    rw [revCard]; omega
  · refine ⟨Finset.card_union_eq_card_add_card.mp (by omega),
      Finset.card_add_iff.mp (by omega), Finset.card_add_iff.mp ?_⟩
    rw [revCard]; omega



theorem exact_supports {u v e f : R} {w z : ℤ}
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : ternary (first u v e f)) (hy : ternary (second u v e f)) :
    (first u v e f).support = (u.support+e.support) ∪ ((rev v).support+f.support) ∧
    (second u v e f).support = (v.support+e.support) ∪ ((rev u).support+f.support) :=
  (support_counting hu hv he hf hi ho hx hy).1

private theorem mulCoeff (a b : R) (k : ℤ) :
    (a*b) k = a.sum (fun i v => v * b (k-i)) := by
  classical
  rw [AddMonoidAlgebra.mul_apply,Finsupp.sum,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finsupp.sum,Finset.sum_eq_single (k-i)]
  · simp
  · intro j _ hji; simp [show i+j≠k by omega]
  · intro hj
    simp [show b (k-i) = 0 by simpa using hj]

private theorem revDot (u x : R) (k : ℤ) :
    (rev u*x) k = ∑ i ∈ u.support, u i*x (k+i) := by
  rw [mulCoeff]
  change (Finsupp.mapDomain (fun j : ℤ => -j) u).sum _ = _
  rw [Finsupp.sum_mapDomain_index]
  · simp [Finsupp.sum]
  · simp
  · intros; apply add_mul

private theorem sumOn (u x : R) (k : ℤ) (s : Finset ℤ) (hs : u.support ⊆ s) :
    (rev u*x) k = ∑ i ∈ s, u i*x (k+i) := by
  rw [revDot]
  apply Finset.sum_subset hs
  intro i _ hi; simp [show u i=0 by simpa using hi]

private theorem inverse (u v e f : R) {w : ℤ} (hi : complementary u v w) :
    rev u * first u v e f + rev v * second u v e f = AddMonoidAlgebra.single 0 w * e := by
  unfold complementary at hi; rw [← hi]; unfold first second; ring

private theorem dot_parity {a b x y : ℤ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (hab : a≠0 ↔ b≠0) (hxy : x≠0 ↔ y≠0) : 2 ∣ a*x+b*y := by
  revert hab hxy
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> decide

private theorem dot_odd {a b x y : ℤ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hx : x = -1 ∨ x = 1) (hy : y = -1 ∨ y = 1)
    (hab : ¬(a≠0 ↔ b≠0)) : ¬2 ∣ a*x+b*y := by
  revert hab
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

/-- The greatest possible discrepancy can only be at or below the
difference between the least common-output index and least outer index. -/
private theorem boundary (u v e f : R) {w : ℤ} (hi : complementary u v w)
    (hu : ternary u) (hv : ternary v)
    (hx : ternary (first u v e f)) (hy : ternary (second u v e f))
    (same : (first u v e f).support = (second u v e f).support)
    (a b : ℤ) (ha : a ∈ (first u v e f).support)
    (leastX : ∀ i ∈ (first u v e f).support, a ≤ i)
    (leastE : ∀ i ∈ e.support, b ≤ i)
    (j : ℤ) (diff : ¬(u j ≠ 0 ↔ v j ≠ 0)) : j ≤ a-b := by
  classical
  let x := first u v e f
  let y := second u v e f
  let s := u.support ∪ v.support
  let ds := s.filter (fun i => ¬(u i≠0 ↔ v i≠0))
  have dj : j ∈ ds := by
    simp only [ds,s,Finset.mem_filter,Finset.mem_union,Finsupp.mem_support_iff]
    exact ⟨by tauto,diff⟩
  let d := ds.max' ⟨j,dj⟩
  have dd : d ∈ ds := Finset.max'_mem _ _
  have dmax := Finset.le_max' ds j dj
  have pd := Finset.mem_filter.mp dd
  by_contra bad
  have ksmall : a-d < b := by omega
  have ez : e (a-d)=0 := by
    by_contra h; have := leastE _ (Finsupp.mem_support_iff.mpr h); omega
  have eq := congrArg (fun v : R => v (a-d)) (inverse u v e f hi)
  change (rev u*x) (a-d)+(rev v*y) (a-d)=((AddMonoidAlgebra.single 0 w*e) : R) (a-d) at eq
  rw [AddMonoidAlgebra.single_mul_apply,neg_zero,zero_add,ez,mul_zero,
    sumOn u x (a-d) s (Finset.subset_union_left),
    sumOn v y (a-d) s (Finset.subset_union_right),← Finset.sum_add_distrib] at eq
  let term := fun i => u i*x (a-d+i)+v i*y (a-d+i)
  change ∑ i ∈ s, term i = 0 at eq
  have sameP (i : ℤ) : x i≠0 ↔ y i≠0 := by
    change first u v e f i≠0 ↔ second u v e f i≠0
    rw [← Finsupp.mem_support_iff,← Finsupp.mem_support_iff,same]
  have rest : 2 ∣ ∑ i ∈ s.erase d, term i := by
    apply Finset.dvd_sum
    intro i hii
    obtain ⟨ind,his⟩ := Finset.mem_erase.mp hii
    by_cases il : i<d
    · have xz : x (a-d+i)=0 := by
        by_contra h; have := leastX _ (Finsupp.mem_support_iff.mpr h); omega
      have yz : y (a-d+i)=0 := by simpa [xz] using (sameP (a-d+i)).symm
      simp [term,xz,yz]
    · have pi : (u i≠0 ↔ v i≠0) := by
        by_contra h
        have imem : i∈ds := Finset.mem_filter.mpr ⟨his,h⟩
        have : i ≤ d := Finset.le_max' ds i imem
        omega
      exact dot_parity (hu i) (hv i) (hx _) (hy _) pi (sameP _)
  have ax : x a≠0 := Finsupp.mem_support_iff.mp ha
  have ay := (sameP a).mp ax
  have odd : ¬2 ∣ term d := by
    change ¬2 ∣ u d*x (a-d+d)+v d*y (a-d+d)
    rw [sub_add_cancel]
    have xx : x a = -1 ∨ x a = 1 := by
      rcases hx a with h|h|h
      · exact Or.inl h
      · exact False.elim (ax h)
      · exact Or.inr h
    have yy : y a = -1 ∨ y a = 1 := by
      rcases hy a with h|h|h
      · exact Or.inl h
      · exact False.elim (ay h)
      · exact Or.inr h
    exact dot_odd (hu d) (hv d) xx yy pd.2
  have sum := Finset.sum_erase_add _ term pd.1
  omega



private theorem discrepancy_le (u v e f : R) {w z : ℤ}
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : ternary (first u v e f)) (hy : ternary (second u v e f))
    (same : (first u v e f).support = (second u v e f).support)
    (hh : (first u v e f).support.Nonempty) (ee : e.support.Nonempty)
    (j : ℤ) (dj : ¬(u j≠0 ↔ v j≠0)) (i : ℤ) (ii : i∈u.support ∪ v.support) : j ≤ i := by
  let a := (first u v e f).support.min' hh
  let b := e.support.min' ee
  have ha : a ∈ (first u v e f).support := Finset.min'_mem _ _
  have hb : b ∈ e.support := Finset.min'_mem _ _
  have hbound := boundary u v e f hi hu hv hx hy same a b ha
    (fun _ h => Finset.min'_le _ _ h) (fun _ h => Finset.min'_le _ _ h) j dj
  have heq := exact_supports hu hv he hf hi ho hx hy
  have ab : i+b ∈ (first u v e f).support := by
    rcases Finset.mem_union.mp ii with iu|iv
    · rw [heq.1]; exact Finset.mem_union_left _ (Finset.add_mem_add iu hb)
    · rw [same,heq.2]; exact Finset.mem_union_left _ (Finset.add_mem_add iv hb)
  have : a ≤ i+b := Finset.min'_le _ _ ab
  omega

private theorem reverse_pair (a b : R) (w : ℤ) (h : complementary a b w) :
    complementary (rev a) (rev b) w := by
  unfold complementary at *; simpa only [double_rev,mul_comm] using h

private theorem reverse_first (u v e f : R) :
    first (rev u) (rev v) (rev e) (rev f)=rev (first u v e f) := by
  simp [first]

private theorem reverse_second (u v e f : R) :
    second (rev u) (rev v) (rev e) (rev f)=rev (second u v e f) := by
  simp [second]

private theorem reverse_ternary (a : R) (ha : ternary a) : ternary (rev a) := by
  intro i; simpa using ha (-i)

private theorem revNonempty (a : R) (ha : a.support.Nonempty) :
    (rev a).support.Nonempty := by
  obtain ⟨i,hi⟩ := ha
  exact ⟨-i,by simpa using hi⟩

/-- A common nonempty output support forces an identical inner support,
assuming the first outer row is nonempty. -/
theorem conjoint {u v e f : R} {w z : ℤ} (hw : 1<w)
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : ternary (first u v e f)) (hy : ternary (second u v e f))
    (same : (first u v e f).support = (second u v e f).support)
    (hh : (first u v e f).support.Nonempty) (ee : e.support.Nonempty) :
    u.support=v.support := by
  classical
  ext j
  simp only [Finsupp.mem_support_iff]
  by_contra dj
  have lower := discrepancy_le u v e f hu hv he hf hi ho hx hy same hh ee j dj
  have hi' := reverse_pair _ _ _ hi
  have ho' := reverse_pair _ _ _ ho
  have upper := discrepancy_le (rev u) (rev v) (rev e) (rev f)
    (reverse_ternary _ hu) (reverse_ternary _ hv) (reverse_ternary _ he) (reverse_ternary _ hf)
    hi' ho' (by rw [reverse_first]; exact reverse_ternary _ hx)
    (by rw [reverse_second]; exact reverse_ternary _ hy)
    (by rw [reverse_first,reverse_second,reverse_support,reverse_support,same])
    (by rw [reverse_first]; exact revNonempty _ hh) (revNonempty _ ee)
    (-j) (by simpa using dj)
  have unique (i : ℤ) (ii : i∈u.support ∪ v.support) : i=j := by
    have l := lower i ii
    have h := upper (-i) (by simpa using ii)
    omega
  have us : u.support ⊆ {j} := fun i h => Finset.mem_singleton.mpr (unique i (Finset.mem_union_left _ h))
  have vs : v.support ⊆ {j} := fun i h => Finset.mem_singleton.mpr (unique i (Finset.mem_union_right _ h))
  have uc := Finset.card_le_card us
  have vc := Finset.card_le_card vs
  simp only [Finset.card_singleton] at uc vc
  have wt := weight_eq hu hv hi
  by_cases uj : j ∈ u.support
  · have vj : j ∉ v.support := by simpa [Finsupp.mem_support_iff.mp uj] using dj
    have vz : v.support=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i h; exact vj ((Finset.mem_singleton.mp (vs h)) ▸ h)
    simp [vz] at wt; omega
  · have uz : u.support=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i h; exact uj ((Finset.mem_singleton.mp (us h)) ▸ h)
    simp [uz] at wt; omega



private theorem neg_ternary (a : R) (h : ternary a) : ternary (-a) := by
  intro i; change -(a i) = -1 ∨ -(a i) = 0 ∨ -(a i) = 1
  rcases h i with h|h|h <;> simp [h]

theorem common_inner {u v e f : R} {w z : ℤ} (hw : 1<w) (hz : 1<z)
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : ternary (first u v e f)) (hy : ternary (second u v e f))
    (same : (first u v e f).support = (second u v e f).support)
    (hh : (first u v e f).support.Nonempty) : u.support=v.support := by
  by_cases ee : e.support.Nonempty
  · exact conjoint hw hu hv he hf hi ho hx hy same hh ee
  have ff : f.support.Nonempty := by
    by_contra fn
    have wt := weight_eq he hf ho
    simp only [Finset.not_nonempty_iff_eq_empty] at ee fn
    simp [ee,fn] at wt; omega
  have ix : first (-(rev v)) (rev u) f (-e) = first u v e f := by simp [first]; ring
  have iy : second (-(rev v)) (rev u) f (-e) = second u v e f := by simp [second,add_comm]
  have hi' : complementary (-(rev v)) (rev u) w := by
    unfold complementary at *; simpa [add_comm,mul_comm] using hi
  have ho' : complementary f (-e) z := by
    unfold complementary at *; simpa [add_comm] using ho
  have h := conjoint hw (neg_ternary _ (reverse_ternary _ hv)) (reverse_ternary _ hu) hf
    (neg_ternary _ he) hi' ho' (ix.symm ▸ hx) (iy.symm ▸ hy) (by rw [ix,iy,same]) (ix.symm ▸ hh) ff
  ext j
  have heq := Finset.ext_iff.mp h (-j)
  have val : (-(rev v) : R) (-j) = -(v j) := by
    change -(rev v (-j)) = _
    simp
  simpa [val] using heq.symm

/-- Translate a finite Laurent row by an integral displacement. -/
noncomputable def shift (t : ℤ) (a : R) : R := AddMonoidAlgebra.single t 1 * a

@[simp] theorem shift_apply (t : ℤ) (a : R) (i : ℤ) : shift t a i = a (i-t) := by
  simp [shift,AddMonoidAlgebra.single_mul_apply,sub_eq_add_neg,add_comm]

private theorem rev_shift (t : ℤ) (a : R) : rev (shift t a)=shift (-t) (rev a) := by
  ext i; simp [sub_eq_add_neg,add_comm]

private theorem shift_norm (t : ℤ) (a b : R) :
    shift t a * shift (-t) b = a*b := by
  unfold shift
  calc
    _ = ((AddMonoidAlgebra.single t 1 * AddMonoidAlgebra.single (-t) 1 : R))*(a*b) := by ring
    _ = a*b := by rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul,
      ← AddMonoidAlgebra.one_def,one_mul]

private theorem shift_second {a b : R} {w : ℤ} (t : ℤ) (h : complementary a b w) :
    complementary a (shift t b) w := by
  unfold complementary at *; simpa [rev_shift,shift_norm] using h

private theorem shift_ternary {a : R} (t : ℤ) (h : ternary a) : ternary (shift t a) := by
  intro i; simpa using h (i-t)

private theorem translated_first (u v e f : R) (t : ℤ) :
    first u (shift t v) e (shift t f) = first u v e f := by
  unfold first
  rw [rev_shift, mul_comm (shift (-t) (rev v)) (shift t f),shift_norm,mul_comm f (rev v)]

private theorem translated_second (u v e f : R) (t : ℤ) :
    second u (shift t v) e (shift t f) = shift t (second u v e f) := by
  unfold second shift; ring

/-- A signed binary interval starts at s, has n columns, and is zero outside. -/
def binaryOn (a : R) (s : ℤ) (n : ℕ) : Prop :=
  ∀ i, if s≤i ∧ i<s+(n:ℤ) then a i = -1 ∨ a i = 1 else a i = 0

private theorem on_ternary {a : R} {s : ℤ} {n : ℕ} (h : binaryOn a s n) : ternary a := by
  intro i; have p := h i
  split at p
  · exact p.imp_right Or.inr
  · exact Or.inr (Or.inl p)

private theorem on_support {a : R} {s : ℤ} {n : ℕ} (h : binaryOn a s n) (i : ℤ) :
    i∈a.support ↔ s≤i ∧ i<s+(n:ℤ) := by
  have p := h i
  rw [Finsupp.mem_support_iff]
  split at p <;> rename_i q
  · rcases p with p|p <;> simp [p,q]
  · simp [q,p]

private theorem on_reverse {a : R} {s : ℤ} {n : ℕ} (h : binaryOn a s n) :
    binaryOn (rev a) (1-s-(n:ℤ)) n := by
  intro i; have p := h (-i)
  have test : (1-s-(n:ℤ)≤i ∧ i<1-s-(n:ℤ)+(n:ℤ)) ↔ (s≤ -i ∧ -i<s+(n:ℤ)) := by omega
  simpa only [test,rev_apply] using p

theorem inner_translate {u v e f : R} {w z a b : ℤ} {n : ℕ}
    (hw : 1<w) (hz : 1<z) (hn : 0<n)
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : binaryOn (first u v e f) a n) (hy : binaryOn (second u v e f) b n) :
    u.support=(shift (a-b) v).support := by
  let t := a-b
  apply common_inner hw hz hu (shift_ternary t hv) he (shift_ternary t hf)
    (shift_second t hi) (shift_second t ho)
  · rw [translated_first]; exact on_ternary hx
  · rw [translated_second]; exact shift_ternary t (on_ternary hy)
  · rw [translated_first,translated_second]
    ext i
    rw [on_support hx,Finsupp.mem_support_iff,shift_apply,← Finsupp.mem_support_iff,on_support hy]
    dsimp [t]
    omega
  · rw [translated_first]
    exact ⟨a,(on_support hx a).mpr (by omega)⟩

/-- Both support conclusions for arbitrary finite signed Laurent inputs. -/
theorem binary_support_rigidity {u v e f : R} {w z a b : ℤ} {n : ℕ}
    (hw : 1<w) (hz : 1<z) (hn : 0<n)
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : binaryOn (first u v e f) a n) (hy : binaryOn (second u v e f) b n) :
    u.support=(shift (a-b) v).support ∧
    e.support=(shift (a+b+(n:ℤ)-1) (rev f)).support := by
  refine ⟨inner_translate hw hz hn hu hv he hf hi ho hx hy, ?_⟩
  have swapX : first e (rev f) u (rev v) = first u v e f := by simp [first,mul_comm]
  have swapY : second e (rev f) u (rev v) = rev (second u v e f) := by simp [second,add_comm,mul_comm]
  have ho' : complementary e (rev f) z := by
    unfold complementary at *; simpa [mul_comm] using ho
  have hi' : complementary u (rev v) w := by
    unfold complementary at *; simpa [mul_comm] using hi
  have p := inner_translate hz hw hn he (reverse_ternary _ hf) hu (reverse_ternary _ hv)
    ho' hi' (swapX.symm ▸ hx) (swapY.symm ▸ on_reverse hy)
  rwa [show a-(1-b-(n:ℤ))=a+b+(n:ℤ)-1 by omega] at p



private theorem shiftCard (t : ℤ) (a : R) : (shift t a).support.card = a.support.card := by
  unfold shift
  rw [AddMonoidAlgebra.support_single_mul _ _ (by intro r; simp) _]
  exact Finset.card_map _

private theorem binaryCard {a : R} {s : ℤ} {n : ℕ} (h : binaryOn a s n) :
    a.support.card=n := by
  have hs : a.support=Finset.Ico s (s+(n:ℤ)) := by ext i; exact (on_support h i).trans Finset.mem_Ico.symm
  rw [hs,Int.card_Ico]; simp

/-- The two weights are even and their half-weights multiply to n/2. -/
theorem binary_weight_factors {u v e f : R} {w z a b : ℤ} {n : ℕ}
    (hw : 1<w) (hz : 1<z) (hn : 0<n)
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : binaryOn (first u v e f) a n) (hy : binaryOn (second u v e f) b n) :
    ∃ i j : ℕ, w=2*(i:ℤ) ∧ z=2*(j:ℤ) ∧ n=2*i*j := by
  obtain ⟨uv,ef⟩ := binary_support_rigidity hw hz hn hu hv he hf hi ho hx hy
  have uvCount := congrArg Finset.card uv
  have efCount := congrArg Finset.card ef
  rw [shiftCard] at uvCount efCount
  rw [reverse_support,Finset.card_neg] at efCount
  have wi := weight_eq hu hv hi
  have wo := weight_eq he hf ho
  rw [← uvCount] at wi
  rw [← efCount] at wo
  have c : complementary (first u v e f) (second u v e f) (w*z) := by
    unfold complementary at *
    rw [normProduct,hi,ho,AddMonoidAlgebra.single_mul_single,zero_add]
  have h := weight_eq (on_ternary hx) (on_ternary hy) c
  rw [binaryCard hx,binaryCard hy,wi,wo] at h
  refine ⟨_,_,show w=2*(u.support.card:ℤ) by omega,
    show z=2*(e.support.card:ℤ) by omega,?_⟩
  exact_mod_cast (show (n:ℤ)=2*(u.support.card:ℤ)*(e.support.card:ℤ) by nlinarith [h])

/-- At twice a prime, every such product has a weight-two factor. -/
theorem twice_prime {u v e f : R} {w z a b : ℤ} {p : ℕ}
    (hw : 1<w) (hz : 1<z) (hp : p.Prime)
    (hu : ternary u) (hv : ternary v) (he : ternary e) (hf : ternary f)
    (hi : complementary u v w) (ho : complementary e f z)
    (hx : binaryOn (first u v e f) a (2*p)) (hy : binaryOn (second u v e f) b (2*p)) :
    w=2 ∨ z=2 := by
  obtain ⟨i,j,wi,wj,n⟩ := binary_weight_factors hw hz (by have := hp.pos; omega) hu hv he hf hi ho hx hy
  have prod : p=i*j := by rw [Nat.mul_assoc] at n; omega
  have div : i∣p := ⟨j,prod⟩
  rcases hp.eq_one_or_self_of_dvd i div with h | h
  · left; simp [wi,h]
  · right; rw [h] at prod
    have : j=1 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← prod,Nat.mul_one]
    simp [wj,this]

#print axioms support_counting
#print axioms binary_support_rigidity
#print axioms binary_weight_factors
#print axioms twice_prime
end TernaryProductLaurent
