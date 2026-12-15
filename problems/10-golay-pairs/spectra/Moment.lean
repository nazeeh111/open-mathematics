import Binomial

/-! In the integral Laurent ring, take the constant coefficient after
specialization to z^k = -s. The signed average is an additive map.
Its value on a logarithmic derivative is a multiple of k. -/
namespace ShortSpectra
open GolayShort GolayDivision Finset
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

structure Period where
  k : ℤ
  s : ℤ
  pos : 0 < k
  sign : s=1 ∨ s= -1

def B (p : Period) : R := bin p.k p.s
def narrow (p : Period) (x : R) : Prop :=
  ∀ i : ℤ, i≤ -p.k ∨ p.k≤i → x i=0

variable (p : Period)

lemma exists_narrow (x : R) : ∃ r : R, narrow p r ∧ B p ∣ x-r := by
  obtain ⟨r,h,d⟩:=small p.pos p.sign x
  refine ⟨r,?_,d⟩
  intro i hi
  by_contra bad
  have := h i (Finsupp.mem_support_iff.mpr bad)
  omega

def cut (x : R) := Classical.choose (exists_narrow p x)

lemma spec (x : R) : narrow p (cut p x) ∧ B p ∣ x-cut p x :=
  Classical.choose_spec (exists_narrow p x)

lemma cut_at (x r : R) (h : narrow p r) (d : B p ∣ x-r) :
    cut p x 0=r 0 := by
  have v : B p ∣ cut p x-r := by
    rw [show cut p x-r=(x-r)-(x-cut p x) by ring]
    exact dvd_sub d (spec p x).2
  have e:=middle_zero p.pos p.sign v (fun i hi => by
    change cut p x i-r i=0
    rw [(spec p x).1 i hi,h i hi,sub_self])
  exact sub_eq_zero.mp e

def avg : R →+ ℤ where
  toFun x := cut p x 0
  map_zero' := cut_at p 0 0 (fun _ _ => rfl) (by simp)
  map_add' x y := by
    change cut p (x+y) 0 = (cut p x+cut p y) 0
    apply cut_at
    · intro i hi
      change cut p x i+cut p y i=0
      rw [(spec p x).1 i hi,(spec p y).1 i hi,add_zero]
    · rw [show x+y-(cut p x+cut p y)=(x-cut p x)+(y-cut p y) by ring]
      exact dvd_add (spec p x).2 (spec p y).2

lemma avg_eq (x : R) (r : R) (h : narrow p r) (d : B p ∣ x-r) : avg p x=r 0 :=
  cut_at p x r h d

lemma avg_short {x : R} (h : narrow p x) : avg p x=x 0 :=
  avg_eq p x x h (by simp)

lemma avg_zero {x : R} (h : B p ∣ x) : avg p x=0 :=
  avg_eq p x 0 (fun _ _=>rfl) (by simpa only [sub_zero] using h)

lemma avg_rev (x : R) : avg p (rev x)=avg p x := by
  have c:=spec p x
  have t : narrow p (rev (cut p x)) := by
    intro i hi
    rw [rev_apply]
    exact c.1 _ (by omega)
  have u := map_dvd rev c.2
  rw [map_sub] at u
  have w:=avg_eq p (rev x) _ t ((flip_bin p.sign p.k).trans u)
  rw [w,rev_apply,neg_zero]
  rfl

lemma avg_nat (m : ℕ) (x : R) : avg p ((m:R)*x)=(m:ℤ)*avg p x := by
  simpa only [nsmul_eq_mul] using map_nsmul (avg p) m x

lemma avg_int (m : ℤ) (x : R) : avg p ((m:R)*x)=m*avg p x := by
  simpa only [zsmul_eq_mul,Int.cast_id] using map_zsmul (avg p) m x

lemma fold_gram (a b : R) : 0 ≤ avg p (gram a b) ∧
    (avg p (gram a b)=0 → B p ∣ a ∧ B p ∣ b) := by
  obtain ⟨u,hu,du⟩:=small p.pos p.sign a
  obtain ⟨v,hv,dv⟩:=small p.pos p.sign b
  have e : avg p (gram a b)=mass u v := by
    apply avg_eq p _ (gram u v)
    · intro i hi
      change (u*rev u) i+(v*rev v) i=0
      rw [short_lag hu i hi,short_lag hv i hi,add_zero]
    · unfold gram
      rw [show a*rev a+b*rev b-(u*rev u+v*rev v)=
          (a*rev a-u*rev u)+(b*rev b-v*rev v) by ring]
      exact dvd_add (gram_cut p.sign du) (gram_cut p.sign dv)
  rw [e]
  refine ⟨mass_nonneg _ _,fun h => ?_⟩
  obtain ⟨rfl,rfl⟩:=mass_zero h.le
  rw [sub_zero] at du dv
  exact ⟨du,dv⟩

def D (x : R) : R :=
  Finsupp.onFinset x.support (fun i => i*x i) (fun i hi =>
    Finsupp.mem_support_iff.mpr (fun h => hi (by change i*x i=0; rw [h,mul_zero])))

lemma D_at (x : R) (i : ℤ) : D x i=i*x i := rfl

lemma D_add (x y : R) : D (x+y)=D x+D y := by
  ext i
  change i*(x i+y i)=i*x i+i*y i
  exact mul_add _ _ _

lemma D_atom (k s : ℤ) : D (atom k s)=atom k (k*s) := by
  ext i
  rw [D_at,atom_at,atom_at]
  by_cases h : k=i
  · subst i; simp
  · simp [h]

lemma D_const (m : ℕ) : D (m:R)=0 := by
  rw [AddMonoidAlgebra.natCast_def]
  change D (atom 0 (m:ℤ))=0
  rw [D_atom,zero_mul]
  ext i
  simp [atom_at]

lemma D_prod (x y : R) : D (x*y)=D x*y+x*D y := by
  ext i
  change D (x*y) i=(D x*y) i+(x*D y) i
  rw [D_at,mulCoeff,mulCoeff,mulCoeff,Finsupp.sum,Finsupp.sum,Finsupp.sum]
  have sub : (D x).support ⊆ x.support := by
    intro j hj
    rw [Finsupp.mem_support_iff,D_at] at hj
    exact Finsupp.mem_support_iff.mpr (fun hz=>hj (by rw [hz,mul_zero]))
  have eq : (∑ j ∈ (D x).support, D x j*y (i-j)) = ∑ j ∈ x.support, D x j*y (i-j) := by
    refine sum_subset sub (fun j _ hj => ?_)
    have h0 : D x j=0:=by simpa using hj
    rw [h0,zero_mul]
  rw [eq,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [D_at,D_at]
  ring

lemma D_bin (k s : ℤ) : D (bin k s)=(k:R)*atom k s := by
  rw [bin,D_add,show D 1=0 by simpa only [Nat.cast_one] using D_const 1,zero_add,D_atom]
  ext i
  rw [←zsmul_eq_mul]
  change atom k (k*s) i=k • atom k s i
  rw [atom_at,atom_at,zsmul_eq_mul,Int.cast_id]
  split <;> simp

theorem moment (x : R) : p.k ∣ avg p (D x) := by
  obtain ⟨r,h,⟨a,ha⟩⟩:=exists_narrow p x
  have j : avg p (D r)=0 := by
    rw [avg_short p (x:=D r) (fun i hi => by rw [D_at,h i hi,mul_zero]),D_at,zero_mul]
  have e : avg p (B p*D a)=0:=avg_zero p (dvd_mul_right _ _)
  rw [sub_eq_iff_eq_add.mp ha,D_add,D_prod,map_add,map_add,e,j,add_zero,add_zero]
  rw [B,D_bin,mul_assoc,avg_int]
  exact dvd_mul_right _ _

#print axioms moment
#print axioms fold_gram
end
end ShortSpectra
