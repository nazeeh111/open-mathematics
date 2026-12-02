import FoldMiddle
import FoldLow

namespace FoldCubic
open FoldMiddle

/-- Ordinary product of J_n = 1+...+z^(n-1) and a width-n multiplier.
Index j in sigma is the multiplier coefficient at exponent j-1. -/
def jProduct (n : Nat) (v : Nat → Bool) (k : Nat) : Bool :=
  sigma n (fun j => decide (j-1 ≤ k ∧ k < j-1+n) && v (j-1))

theorem oppositeBlocks (n : Nat) (v : Nat → Bool) (k : Nat) (hk : k<n) :
    (jProduct n v k ^^ jProduct n v (n+k)) = sigma n (fun j => v (j-1)) := by
  unfold jProduct
  rw [← sx]
  apply congr_s
  intro j jp jb
  by_cases h : j-1≤k
  · have h1 : j-1≤k ∧ k<j-1+n := by omega
    have h2 : ¬(j-1≤n+k ∧ n+k<j-1+n) := by omega
    simp [h1,h2]
  · have h1 : ¬(j-1≤k ∧ k<j-1+n) := by omega
    have h2 : j-1≤n+k ∧ n+k<j-1+n := by omega
    simp [h1,h2]

private theorem beyond (n : Nat) (v : Nat → Bool) (k : Nat) (hk : 2*n-1≤k) :
    jProduct n v k = false := by
  unfold jProduct
  rw [← sf n]
  apply congr_s
  intro j jp jb
  have h : ¬(j-1≤k ∧ k<j-1+n) := by omega
  simp [h]

/-- Divisibility by J, a bound on its multiplier, and reversal of F
imply equality of the two blocks at distance 2p; this is K²|F. -/
theorem doubleBlocks (p : Nat) (hp : 0<p) (f v : Nat → Bool)
    (hprod : ∀ i, f i = jProduct (2*p) v i)
    (hrev : ∀ i, i ≤ 4*p-2 → f i=f (4*p-2-i)) :
    ∀ k, k < 2*p → f k=f (2*p+k) := by
  have mom (j : Nat) (hj : j<2*p) :
      (f j ^^ f (2*p+j)) = sigma (2*p) (fun l => v (l-1)) := by
    rw [hprod,hprod,oppositeBlocks _ _ _ hj]
  have h := mom (p-1) (by omega)
  have he : 4*p-2-(p-1)=2*p+(p-1) := by omega
  have hr := hrev (p-1) (by omega)
  rw [he] at hr
  rw [← hr] at h
  simp at h
  intro k hk
  have x:=mom k hk
  rw [h] at x
  have eq_of_xor (a b : Bool) : (a ^^ b)=false → a=b := by
    cases a <;> cases b <;> decide
  exact eq_of_xor _ _ x

/-- The compressed cubic test and the low ordinary test together imply full
ordinary equality. The top coefficient hypothesis is supplied by
FoldMiddle.middle_fixed when p=1 mod 4 and the centered folds are inverses. -/
theorem exact_from_two_halves (m : Nat) (f v : Nat → Bool)
    (hprod : ∀ i, f i=jProduct (2*(2*m+1)) v i)
    (hrev : ∀ i, i≤4*(2*m+1)-2 → f i=f (4*(2*m+1)-2-i))
    (htop : f (2*m)=false)
    (hcubic : ∀ i, i<m → f (2*(2*m+1)+i)=f (3*(2*m+1)+i))
    (hlow : ∀ i, i<m → f i=false) :
    ∀ i, f i=false := by
  let p := 2*m+1
  have hp : p=2*m+1 := rfl
  have dbl := doubleBlocks p (by omega) f v hprod hrev
  have hc (i : Nat) (hi : i<m) : f (p+i)=false := by
    have h:=hcubic i hi
    change f (2*p+i)=f (3*p+i) at h
    rw [← dbl i (by omega),show 3*p+i=2*p+(p+i) by omega,← dbl (p+i) (by omega)] at h
    exact h.symm.trans (hlow i hi)
  have out (i : Nat) (hi : 4*p-1≤i) : f i=false := by
    rw [hprod]
    exact beyond _ _ _ (by omega)
  have last : f (2*p-1)=false := by
    rw [dbl _ (by omega)]
    exact out _ (by omega)
  have rev (i : Nat) (hi : i<2*p-1) : f i=f (2*p-2-i) := by
    have eq := hrev i (by omega)
    rw [← hp,show 4*p-2-i=2*p+(2*p-2-i) by omega,←dbl _ (by omega)] at eq
    exact eq
  have sub (i : Nat) (hi : i<2*p) : f i=false := by
    by_cases small : i<m
    · exact hlow i small
    by_cases mid : i<p-1
    · rw [rev _ (by omega),show 2*p-2-i=p+(p-2-i) by omega]
      exact hc _ (by omega)
    by_cases eq : i=2*m
    · simpa [eq] using htop
    by_cases upper : i<p+m
    · rw [show i=p+(i-p) by omega]
      exact hc _ (by omega)
    by_cases edge : i=2*p-1
    · simpa [edge] using last
    rw [rev _ (by omega)]
    exact hlow _ (by omega)
  intro i
  by_cases a : i<2*p
  · exact sub i a
  by_cases b : i<4*p
  · rw [show i=2*p+(i-2*p) by omega,←dbl _ (by omega)]
    exact sub _ (by omega)
  exact out i (by omega)

/-- Combined length-146 implication. All hypotheses are concrete coefficient
conditions. The inverse condition is given directly in centered cyclic coordinates. -/
theorem exact146 (f v s t : Nat → Bool)
    (hprod : ∀ i, f i=jProduct 146 v i)
    (hrev : ∀ i, i≤290 → f i=f (290-i))
    (hmiddle : f 72=ordinaryMiddle 36 s t)
    (hinv : ∀ k, 0<k → k≤36 → productCoeff 36 (centered 36 s) (centered 36 t) k=false)
    (hcubic : ∀ i, i<36 → f (146+i)=f (219+i))
    (hlow : ∀ i, i<36 → f i=false) :
    ∀ i, f i=false := by
  have ht : f 72=false :=
    hmiddle.trans ((ordinary_eq_paired 36 s t).trans (middle73_zero s t hinv))
  exact exact_from_two_halves 36 f v hprod hrev ht hcubic hlow

#print axioms exact146
#print axioms exact_from_two_halves
end FoldCubic
