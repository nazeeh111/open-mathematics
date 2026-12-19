import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reflection test for the aligned split of a binary Golay pair.
The first section uses signed identities, so it also applies in characteristic two.
The last theorem treats all signs on the surviving nonzero support. -/
namespace GolayReflection
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

section Minor
variable {K : Type*} [CommRing K]
variable {a b c d x y J X Y W : K}

theorem minor (j : J = a+x*b+y*d+x*y*c) (l : X = a+d+x*(b+c))
    (r : Y = a+b+y*(c+d)) (w : W = a+b+c+d) :
    J*W-X*Y = (1-x)*(1-y)*(a*c-b*d) := by
  rw [j,l,r,w]
  ring

theorem recover (j : J = a+x*b+y*d+x*y*c) (l : X = a+d+x*(b+c))
    (r : Y = a+b+y*(c+d)) (w : W = a+b+c+d) :
    J = (1-y)*(a+x*b)+y*X ∧ J = (1-x)*(a+y*d)+x*Y ∧
    Y = (1-y)*(a+b)+y*W ∧
    (1-x)*(1-y)*a = J-x*Y-y*X+x*y*W := by
  rw [j,l,r,w]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem zeroCase (w : a+b+c+d=0) :
    (a+d)*(a+b) = -(a*c-b*d) := by
  calc
    _ = a*(a+b+c+d)-(a*c-b*d) := by ring
    _ = _ := by rw [w]; ring

end Minor

theorem widths {n s t L w u v e f i j : ℕ}
    (sum : L+s+t=n) (lo : 0<u ∧ 0<v) (ord : u+v=w)
    (left : 2*u+2*i+e+t=n) (right : 2*v+2*j+f+s=n) :
    2≤w ∧ 2*(i+j)+e+f+2*w=n+L ∧
    i+1≤(n-t-e)/2 ∧ (n-t-e)/2+1≤i+w ∧
    j+1≤(n-s-f)/2 ∧ (n-s-f)/2+1≤j+w := by omega

section Triangle
open Finset

/-- The rows are translated separately to start at zero. -/
def sitesA : List ℕ := [0,2,4,6,8,10,12,14,16,18,20,21,23,25,27,29,31,33,35,37,39,41,42,43,45,47,49,51,53,55,57,59,61,86,88,90,92,94,96,98,100,102,104]
def sitesB : List ℕ := [0,2,4,6,8,10,12,14,16,18,21,23,25,27,29,31,33,35,37,39,43,45,47,49,51,53,55,57,59,61,62,84,86,88,90,92,94,96,98,100,102,104]
def OnSites (S : List ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ i, i < 105 → (i ∈ S → a i * a i = 1) ∧ (i ∉ S → a i = 0)

def lag (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range (105-k), a i * a (i+k)

lemma uniqueEdge {S : List ℕ} {a : ℕ → ℤ} {j k : ℕ}
    (s : OnSites S a) (hj : j<105-k)
    (h : ∀ i : Fin (105-k), i.val ∈ S → i.val+k ∈ S → i.val=j) :
    lag a k = a j * a (j+k) := by
  apply sum_eq_single_of_mem j (mem_range.mpr hj)
  intro i hi ne
  have bound := mem_range.mp hi
  by_cases u : i ∈ S
  · have v : i+k ∉ S := fun v => ne (h ⟨i,bound⟩ u v)
    rw [(s _ (by omega)).2 v,mul_zero]
  · rw [(s _ (by omega)).2 u,zero_mul]

/-- The six signed edges form two triangles. -/
theorem triangles {a b c d e f : ℤ}
    (da : d*d=1) (ea : e*e=1) (fa : f*f=1)
    (aa : a*a=1) (ba : b*b=1) (ca : c*c=1)
    (u : a*b+e*f=0) (v : b*c+d*e=0) (w : a*c+d*f=0) : False := by
  have h : (1:ℤ) = -1 := by
    calc
      1 = (a*b)*(b*c)*(a*c) := by
        rw [show a*b*(b*c)*(a*c) = a*a*(b*b)*(c*c) by ring,aa,ba,ca,one_mul,one_mul]
      _ = (-(e*f))*(-(d*e))*(-(d*f)) := by
        rw [show a*b= -(e*f) by linarith,show b*c= -(d*e) by linarith,
            show a*c= -(d*f) by linarith]
      _ = -(d*d*(e*e)*(f*f)) := by ring
      _ = -1 := by rw [da,ea,fa,one_mul,one_mul]
  omega

/-- All sign assignments are excluded directly by three ordinary lag sums. -/
theorem noSigns {a b : ℕ → ℤ} (ha : OnSites sitesA a) (hb : OnSites sitesB b)
    (golay : ∀ k, 0<k → k<105 → lag a k + lag b k = 0) : False := by
  have p := golay 42 (by decide) (by decide)
  have q := golay 62 (by decide) (by decide)
  have r := golay 104 (by decide) (by decide)
  rw [uniqueEdge (j:=0) (k:=42) ha (by decide) (by decide),
      uniqueEdge (j:=62) (k:=42) hb (by decide) (by decide)] at p
  rw [uniqueEdge (j:=42) (k:=62) ha (by decide) (by decide),
      uniqueEdge (j:=0) (k:=62) hb (by decide) (by decide)] at q
  rw [uniqueEdge (j:=0) (k:=104) ha (by decide) (by decide),
      uniqueEdge (j:=0) (k:=104) hb (by decide) (by decide)] at r
  exact triangles ((hb 0 (by decide)).1 (by decide)) ((hb 62 (by decide)).1 (by decide))
    ((hb 104 (by decide)).1 (by decide)) ((ha 0 (by decide)).1 (by decide))
    ((ha 42 (by decide)).1 (by decide)) ((ha 104 (by decide)).1 (by decide)) p q r
end Triangle

#print axioms minor
#print axioms recover
#print axioms zeroCase
#print axioms widths
#print axioms uniqueEdge
#print axioms triangles
#print axioms noSigns
end GolayReflection
