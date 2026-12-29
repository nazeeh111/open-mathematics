import FiveBlockBoundary
import ColumnTracks

/-! Applications of the unrestricted branch. The scaled example uses
the original tile order and both wall remainders. -/

namespace PalletLoading.FiveBlockFamily

/-- The special height used in the separation statement. -/
theorem top_height {b d J : ℕ} (side : b=3*d+1) (hd : 2≤d) (hj : 2≤J) (n : ℕ) :
    RealPacks (3*J*b+1) (4*b-2) 3 b n ↔ n≤J*(4*b-2)+1 := by
  rw [show 4*b-2=3*b+(b-2) by omega]
  exact exact_count side hj (by omega) (by omega) le_rfl n

/-- In this branch the area test alone decides every requested count. -/
theorem area_iff {b d J r : ℕ} (side : b=3*d+1) (hj : 2≤J) (hr : 5≤r)
    (rmod : r%3=2) (small : r≤b-2) (n : ℕ) :
    RealPacks (3*J*b+1) (3*b+r) 3 b n ↔ n*(3*b)≤(3*J*b+1)*(3*b+r) := by
  have pos : 0<3*b := by omega
  have bound : (3*J*b+1)*(3*b+r)/(3*b)=J*(3*b+r)+1 := by
    rw [area_identity,add_comm,mul_comm (J*(3*b+r)+1),
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega),zero_add]
  rw [exact_count side hj hr rmod small n,← Nat.le_div_iff_mul_le pos,bound]

/-- The five original inputs may have either ordering of pallet and tile
sides. A common tile factor need not divide either pallet side. Sorting both
pairs of walls also handles J=1, when the designated width is shorter. -/
theorem original {A B u v b d J r : ℕ} (hu : 0<u) (n : ℕ)
    (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J) (rmod : r%3=2) (small : r≤b-2) :
    let g := u.gcd v
    let W := 3*J*b+1
    let H := 3*b+r
    min (u/g) (v/g) = 3 → max (u/g) (v/g) = b →
    max (A/g) (B/g) = max W H → min (A/g) (B/g) = min W H →
    (RealPacks A B u v n ↔ n≤J*H+(if 2≤J ∧ 5≤r then 1 else 0)) := by
  intro g W H short long wide high
  refine (normalize_gcd hu).trans (Fronts.sorted_iff.trans ?_)
  change RealPacks (max (A/g) (B/g)) (min (A/g) (B/g))
    (min (u/g) (v/g)) (max (u/g) (v/g)) n ↔ _
  rw [short,long,wide,high]
  have hb : 3≤b := by omega
  have canon := Fronts.sorted_iff (W:=W) (H:=H) (a:=3) (b:=b) (n:=n)
  rw [min_eq_left hb,max_eq_right hb] at canon
  exact canon.symm.trans (unrestricted side hd hj rmod small n)

/-- The original 43 by 26 board uses just the eleven core grids. -/
theorem example43 (n : ℕ) : RealPacks 43 26 3 7 n ↔ n≤53 :=
  top_height (d:=2) (J:=2) (b:=7) rfl (by decide) (by decide) n

/-- The same capacity after a factor of seven, both swaps and remainders. -/
theorem example188 (n : ℕ) : RealPacks 188 302 49 21 n ↔ n≤53 :=
  original (b:=7) (d:=2) (J:=2) (r:=5) (by decide) n rfl
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl

/-- The J=1 case with width and height reversed and both walls rounded. -/
theorem example155 (n : ℕ) : RealPacks 188 155 49 21 n ↔ n≤26 :=
  original (b:=7) (d:=2) (J:=1) (r:=5) (by decide) n rfl
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl

/-- With b=10, J=3 and r=8 all fourteen grids have positive area. -/
theorem example91 (n : ℕ) : RealPacks 91 38 3 10 n ↔ n≤115 :=
  top_height (d:=3) (J:=3) (b:=10) rfl (by decide) (by decide) n

/-- Both walls grow exponentially. The theorem leaves each exponent free. -/
theorem exponential (i j n : ℕ) :
    let b := 3*2^(i+1)+1
    let J := 2^(j+1)
    RealPacks (3*J*b+1) (4*b-2) 3 b n ↔ n≤J*(4*b-2)+1 := by
  have big (k : ℕ) : 2≤2^(k+1) := by
    have pos : 0<(2:ℕ)^k := pow_pos (by decide) _
    rw [pow_succ]
    omega
  exact top_height rfl (big i) (big j) n

set_option exponentiation.threshold 4096 in
/-- A concrete instance with more than 2^4352 tiles, still decided for
all n by the same symbolic proof with no expansion of the layout. -/
theorem example_large (n : ℕ) :
    let b := 3*2^256+1
    let J := 2^4096
    RealPacks (3*J*b+1) (4*b-2) 3 b n ↔ n≤J*(4*b-2)+1 :=
  exponential 255 4095 n

#print axioms top_height
#print axioms area_iff
#print axioms original
#print axioms example43
#print axioms example188
#print axioms example155
#print axioms example91
#print axioms exponential
#print axioms example_large

end PalletLoading.FiveBlockFamily
