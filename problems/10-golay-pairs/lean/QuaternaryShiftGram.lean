import Golay
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace QuaternaryShiftGram
open scoped BigOperators

/-- Independent fair common block signs. Each product uses only a two-sign
marginal. The four-point total avoids division and is four times its mean. -/
def four (f : ℤ → ℤ → ℤ) : ℤ := f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)

def productAt (n : ℕ) (x y : ℤ → ℤ) (a b : ℤ) : ℤ :=
  four fun e f => (e*x (a%n))*((if a/n=b/n then e else f)*y (b%n))

def pad (n : ℕ) (y : ℤ → ℤ) (u : ℤ) : ℤ :=
  if 0≤u ∧ u<n then y u else 0

theorem sign_average (n : ℕ) (x y : ℤ → ℤ) (a b : ℤ) :
    productAt n x y a b = if a/n=b/n then 4*x (a%n)*y (b%n) else 0 := by
  by_cases h : a/(n:ℤ)=b/n <;> simp [productAt,four,h]
  all_goals ring

private theorem product_translate (n : ℕ) (hn : 0 < (n:ℤ)) (x y : ℤ → ℤ) (a d : ℤ) :
    productAt n x y a (a+d)=4*x (a%n)*pad n y (a%n+d) := by
  rw [sign_average]
  have decomp : a+d=(a%n+d)+(a/n)*n := by
    have h:=Int.emod_add_ediv a n
    rw [Int.mul_comm (n:ℤ)] at h
    omega
  have same : a/(n:ℤ)=(a+d)/n ↔ 0≤a%n+d ∧ a%n+d<n := by
    rw [eq_comm,Int.ediv_eq_iff_of_pos hn]
    constructor <;> intro h <;> omega
  by_cases h : a/(n:ℤ)=(a+d)/n
  · rw [if_pos h,pad,if_pos (same.mp h)]
    have r : (a+d)%(n:ℤ)=a%n+d := by
      rw [decomp,Int.add_mul_emod_self,Int.emod_eq_of_lt (same.mp h).1 (same.mp h).2]
    rw [r]
  · rw [if_neg h,pad,if_neg (fun q => h (same.mpr q))]; ring

/-- The ordinary lag sum is zero padded at the right and left endpoints. -/
def lag (n : ℕ) [NeZero n] (x y : ℤ → ℤ) (d : ℤ) : ℤ :=
  ∑ u : ZMod n, x u.val * pad n y (u.val+d)

/-- Sum of the translated signed block products over one period. -/
def shifted (n : ℕ) [NeZero n] (x y : ℤ → ℤ) (r s : ℤ) : ℤ :=
  ∑ k : ZMod n, productAt n x y ((k.val:ℤ)-r) ((k.val:ℤ)-s)

theorem shifted_eq_lag (n : ℕ) [NeZero n] (x y : ℤ → ℤ) (r s : ℤ) :
    shifted n x y r s = 4 * lag n x y (r-s) := by
  have hn : 0 < (n:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let g : ZMod n → ℤ := fun u => x u.val * pad n y (u.val+(r-s))
  have each (k : ZMod n) :
      productAt n x y ((k.val:ℤ)-r) ((k.val:ℤ)-s) = 4*g (k-(r:ZMod n)) := by
    have h : ((k.val:ℤ)-r+(r-s))=k.val-s := by omega
    rw [←h,product_translate n hn]
    have rem : ((k.val:ℤ)-r) % n = ((k-(r:ZMod n)).val:ℤ) := by
      rw [←ZMod.val_intCast,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [rem]
    dsimp [g]; ring
  unfold shifted
  simp_rw [each]
  rw [←Finset.mul_sum]
  congr 1
  exact (Equiv.subRight (r:ZMod n)).sum_comp g

private theorem product_swap (n : ℕ) (x y : ℤ → ℤ) (a b : ℤ) :
    productAt n x y a b=productAt n y x b a := by
  rw [sign_average,sign_average]
  by_cases e : a/(n:ℤ)=b/n
  · rw [if_pos e,if_pos e.symm]; ring
  · rw [if_neg e,if_neg (Ne.symm e)]

private theorem shifted_swap (n : ℕ) [NeZero n] (x y : ℤ → ℤ) (r s : ℤ) :
    shifted n x y r s=shifted n y x s r := by
  unfold shifted
  apply Finset.sum_congr rfl
  intro k _; exact product_swap n x y _ _

theorem lag_swap (n : ℕ) [NeZero n] (x y : ℤ → ℤ) (d : ℤ) :
    lag n x y d=lag n y x (-d) := by
  have h:=shifted_swap n x y d 0
  rw [shifted_eq_lag,shifted_eq_lag,sub_zero,zero_sub] at h
  omega

/-- Four times the mean Gram entry for the shifted columns
C(k,j)=A(k-d+j)-i B(k-j), with conjugation on the first column. -/
def gram (n : ℕ) [NeZero n] (a b : ℤ → ℤ) (d j l : ℤ) : ℤ × ℤ :=
  (shifted n a a (d-j) (d-l) + shifted n b b j l,
   shifted n b a j (d-l) - shifted n a b (d-j) l)

theorem gram_eq (n : ℕ) [NeZero n] (a b : ℤ → ℤ) (d j l : ℤ) :
    gram n a b d j l=(4*(lag n a a (l-j)+lag n b b (l-j)),0) := by
  unfold gram
  simp only [shifted_eq_lag]
  rw [lag_swap n b b (j-l),lag_swap n b a (j-(d-l))]
  have h₁ : d-j-(d-l)=l-j := by omega
  have h₂ : -(j-l)=l-j := by omega
  have h₃ : -(j-(d-l))=d-j-l := by omega
  rw [h₁,h₂,h₃,mul_add,sub_self]

theorem zero_off_diagonal (n : ℕ) [NeZero n] (a b : ℤ → ℤ)
    (complementary : ∀ h : ℤ, 0<h → lag n a a h+lag n b b h=0)
    (d j l : ℤ) (different : j≠l) : gram n a b d j l=(0,0) := by
  rw [gram_eq]
  by_cases pos : 0<l-j
  · rw [complementary _ pos]; rfl
  · rw [lag_swap n a a (l-j),lag_swap n b b (l-j),complementary _ (by omega)]; rfl

private theorem sum_values (n : ℕ) [NeZero n] (f : ℕ → ℤ) :
    (∑ u : ZMod n, f u.val)=∑ i ∈ Finset.range n, f i := by
  apply Finset.sum_bij (fun (u : ZMod n) _ => u.val)
  · intro u _; exact Finset.mem_range.mpr u.val_lt
  · intro u _ v _ h; exact ZMod.val_injective n h
  · intro i hi
    exact ⟨(i:ZMod n),Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
  · intro _ _; rfl

private theorem list_range_sum (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, f i)=((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

def extend (x : Golay.Row) : ℤ → ℤ := fun i => x i.toNat

theorem lag_corr (n : ℕ) [NeZero n] (x : Golay.Row) (k : ℕ) :
    lag n (extend x) (extend x) k=Golay.corr n k x := by
  unfold lag
  rw [sum_values n (fun i => extend x i * pad n (extend x) ((i:ℤ)+k))]
  let f : ℕ → ℤ := fun i => x i*x (i+k)
  have part (i : ℕ) : extend x i * pad n (extend x) ((i:ℤ)+k) =
      if i<n-k then f i else 0 := by
    unfold extend pad f
    by_cases h : i<n-k
    · rw [if_pos h,if_pos (by omega)]
      simp only [← Nat.cast_add,Int.toNat_natCast]
    · rw [if_neg h,if_neg (by omega),mul_zero]
  simp_rw [part]
  rw [← Finset.sum_filter]
  have sets : (Finset.range n).filter (fun i => i<n-k)=Finset.range (n-k) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [sets,list_range_sum]
  rfl

/-- The input here is the repository's ordinary finite-row Golay predicate. -/
theorem golay_gram (n : ℕ) [NeZero n] (a b : Golay.Row) (h : Golay.complementary n a b)
    (d j l : ℤ) (different : j≠l) : gram n (extend a) (extend b) d j l=(0,0) := by
  apply zero_off_diagonal _ _ _ _ _ _ _ different
  intro k hk
  lift k to ℕ using (by omega)
  rw [lag_corr,lag_corr]
  by_cases bound : k<n
  · exact h k (by omega) bound
  · simp [Golay.corr,Nat.sub_eq_zero_of_le (by omega : n≤k)]

private theorem lag_zero (n : ℕ) [NeZero n] (x : Golay.Row) (h : Golay.binary n x) :
    lag n (extend x) (extend x) 0=n := by
  unfold lag
  calc
    _ = ∑ _u : ZMod n, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro u _
      have bound : (u.val:ℤ)<n := by exact_mod_cast u.val_lt
      simp only [add_zero,pad,if_pos (And.intro (Int.natCast_nonneg _) bound),extend,Int.toNat_natCast]
      rcases h u.val u.val_lt with t|t <;> rw [t] <;> decide
    _ = n := by simp [ZMod.card]

theorem binary_gram (n : ℕ) [NeZero n] (a b : Golay.Row)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (h : Golay.complementary n a b)
    (d j l : ℤ) : gram n (extend a) (extend b) d j l = if j=l then (8*(n:ℤ),0) else (0,0) := by
  by_cases e : j=l
  · subst l; rw [if_pos rfl,gram_eq,sub_self,lag_zero n a ha,lag_zero n b hb]
    congr 1; ring
  · rw [if_neg e]; exact golay_gram n a b h d j l e

#print axioms binary_gram
#print axioms lag_corr
#print axioms golay_gram
#print axioms sign_average
#print axioms shifted_eq_lag
#print axioms gram_eq
#print axioms zero_off_diagonal
end QuaternaryShiftGram
