import StackConclusion
import BackwardSteps
import MixedVisits

/-! Original decision instances, including a large family member.
The two axes in these statements are in the order of construction. -/
namespace PalletLoading.Examples25
open Staggered.Stacks

theorem first (n : ℕ) : RealPacks 17222 15696 29 218 n ↔ n ≤ 42758 :=
  folded (a:=29) (b:=218) (d:=15) (u:=2) (t:=21) (s:=7)
    (m:=5) (q:=2) (K:=2) (J:=1) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) n

theorem attained : RealPacks 17222 15696 29 218 42758 :=
  (first _).2 (by decide)

theorem excluded : ¬ RealPacks 17222 15696 29 218 42759 := by
  rw [first]
  decide

theorem scaled (n : ℕ) : RealPacks 120559 109875 203 1526 n ↔ n ≤ 42758 :=
  original (a:=29) (b:=218) (d:=15) (u:=2) (t:=21) (s:=7)
    (m:=5) (q:=2) (K:=2) (J:=1) (g:=7) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) n

theorem second (n : ℕ) : RealPacks 39270 41055 31 357 n ↔ n ≤ 145679 :=
  folded (a:=31) (b:=357) (d:=23) (u:=2) (t:=17) (s:=11)
    (m:=6) (q:=1) (K:=3) (J:=2) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) n

theorem huge (n : ℕ) :
    let z : ℕ := 2^51+1
    let h := z*z
    let M := h*(z*(z-1)+1)
    let x := 2*M+1
    let t := (2*h+1)*M+h
    let a := 2*t+2*h+1
    let b := (x+1)*a-(a-1)/h
    RealPacks ((z*a+t)*b) ((z*a+h*x)*b) a b n ↔
      n ≤ ((z*a+t)*b)*((z*a+h*x)*b)/(a*b) := by
  intro z h M x t a b
  exact folded (K:=z) (t:=t) (s:=x) (q:=h) (a:=a) (b:=b)
    (d:=(x+1)*h-1) (u:=h) (m:=M) (J:=z-1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n


theorem short_example : RealPacks 1012 874 13 46 1478 := by
  have p : Instance 13 46 2 7 3 9 1 2 1 := by constructor <;> decide
  exact p.one_down 0 1478 (by decide)

theorem long_example (n : ℕ) : RealPacks 1610 874 13 46 n ↔ n≤2353 := by
  have p : Instance 13 46 2 7 3 9 2 2 1 := by constructor <;> decide
  exact p.exact_count (by decide) (by decide) 0 n

theorem corrected_entries (n : ℕ) : RealPacks 5244 6003 55 69 n ↔ n≤8295 := by
  have p : Instance 55 69 4 5 8 21 1 3 3 := by constructor <;> decide
  exact p.exact_count (by decide) (by decide) 0 n

theorem color_example (n : ℕ) : RealPacks 425 323 11 17 n ↔ n≤733 := by
  have p : Instance 11 17 2 3 4 3 2 1 1 := by constructor <;> decide
  constructor
  · intro pack
    by_contra! bad
    have top : RealPacks 425 323 11 17 734 := Samples.restrict pack bad
    have test := p.necessary (by decide) 0 top
    exact (by decide : ¬4*(3*17%11)≤1*17) test
  · intro le
    exact p.one_down 0 n (show n+1≤734 by omega)

theorem backward_steps (n : ℕ) : RealPacks 992 1760 21 32 n ↔ n≤2598 :=
  Staggered.Backward.example2598 n

theorem backward_scaled (n : ℕ) : RealPacks 9929 17601 210 320 n ↔ n≤2598 := by
  rw [normalize_factor (g:=10) (by decide) (by decide) (by decide)]
  exact backward_steps n

#print axioms short_example
#print axioms long_example
#print axioms corrected_entries
#print axioms color_example
#print axioms backward_steps
#print axioms backward_scaled
#print axioms first
#print axioms attained
#print axioms excluded
#print axioms scaled
#print axioms second
#print axioms huge
end PalletLoading.Examples25
