import Init

namespace Quartets

theorem six (x y z w : Int) :
    (y-x)+(z-x)+(w-x)+(z-y)+(w-y)+(w-z) =
    2*(z+w-x-y)+(y-x+w-z) := by omega

theorem exclude (n u k v : Int) (hn : 64 ≤ n) (hr : n = 6*k+4)
    (hu : u = 2*v) (hl : n-2 ≤ 6*u)
    (hh : u*u+2*u ≤ 2*n+20) : False := by
  have ht : 12 ≤ u := by omega
  have hs : n ≤ 6*u-2 := by omega
  have hm := Int.mul_nonneg (show 0 ≤ u-12 by omega) (show 0 ≤ u+2 by omega)
  simp only [Int.sub_mul, Int.mul_add] at hm
  omega

#print axioms six
#print axioms exclude
end Quartets
