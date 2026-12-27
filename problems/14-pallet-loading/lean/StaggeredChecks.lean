import StaggeredGrids
import FoldedGrids
import PeriodProfiles

namespace PalletLoading.Examples24
open Staggered

theorem fitting : RealPacks 1591 1548 14 43 4091 :=
  (example4091 _).2 (by decide)

theorem too_many : ¬ RealPacks 1591 1548 14 43 4092 := by
  rw [example4091]
  decide

theorem transformed (n : ℕ) : RealPacks 3395 1873 56 117 n ↔ n ≤ 970 := by
  have hx : PeriodProfiles.Match 56 11 5 29 2 := by constructor <;> decide
  have hy : PeriodProfiles.Match 56 11 5 16 1 := by constructor <;> decide
  have e := PeriodProfiles.transfer (b:=117) (D:=23) (d:=2) hx hy
    (by decide) (by decide) (by decide) (by decide) rfl rfl n
  exact e.trans (example970 n)

theorem area_gap (n : ℕ) : RealPacks 3279 1811 54 113 n ↔ n ≤ 970 := by
  have hx : PeriodProfiles.Match 54 11 5 29 2 := by constructor <;> decide
  have hy : PeriodProfiles.Match 54 11 5 16 3 := by constructor <;> decide
  have e := PeriodProfiles.transfer (b:=113) (D:=23) (d:=2) hx hy
    (by decide) (by decide) (by decide) (by decide) rfl rfl n
  exact e.trans (example970 n)

theorem scaled (n : ℕ) :
    RealPacks (1591*7+5) (1548*7+1) (14*7) (43*7) n ↔ n ≤ 4091 :=
  original_folded (g:=7) (K:=2) (t:=9) (s:=8) (q:=2) (a:=14) (b:=43) (d:=3) (m:=5)
    (h:=1) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
    (by decide) (by decide) n

theorem huge (n : ℕ) :
    let q : ℕ := 2^100+1
    let M := (q-1)*q+1
    let a := 4*q*M+2*q+2
    let b := M*a+1
    let s := q*(2*M+1)
    let t := 2*q*M+1
    RealPacks ((q*a+t)*b) ((q*a+s)*b) a b n ↔
       n ≤ ((q*a+t)*b)*((q*a+s)*b)/(a*b) := by
  intro q M a b s t
  exact folded (K:=q) (t:=t) (s:=s) (q:=q) (a:=a) (b:=b) (d:=M) (m:=q*M) (h:=q-1)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n

#print axioms fitting
#print axioms too_many
#print axioms transformed
#print axioms area_gap
#print axioms scaled
#print axioms huge
end PalletLoading.Examples24
