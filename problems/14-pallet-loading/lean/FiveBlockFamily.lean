import ThreeSquares
import FrameRegions

/-! The unrestricted packing from the five-block separation theorem.
The eleven grids in the small rectangle can be extended by three grids.
Empty grids at the endpoints of the parameter range contribute no tiles.
This construction does not assert that any of the grids arise from a cut. -/

namespace PalletLoading.FiveBlockFamily
open Lines Grids Samples

variable {b d s k r J n : ℕ}

/-- The eleven grids A through K, in table order. The long side is b = 3d+1.
The last two arguments of Hor and Ver count columns and rows of tiles. -/
def core (b d : ℕ) : List Box :=
  [Hor b 0 0 2 (d+2),
   Ver b 0 (b+5) (2*d+1) 2,
   Ver b (2*b) 0 (2*d+1) 1,
   Hor b (2*b) b 2 1,
   Ver b (2*b+1) (b+3) d 1,
   Hor b (2*b+1) (2*b+3) 1 d,
   Hor b (3*b) (b+3) 1 d,
   Hor b (4*b+1) 0 2 (d+1),
   Ver b (4*b) (b+2) (2*d+1) 1,
   Ver b (3*b+1) (2*b+2) b 1,
   Hor b (2*b+1) (3*b+2) 4 1]

/-- Put s horizontal rows on top, then fill the extra width 3kb at right
in two strips of heights 2b and b+r. Here r = 3s+5 and J = k+2. -/
def grids (b d s k : ℕ) : List Box :=
  core b d ++
  [Hor b 0 (3*b+5) 6 s,
   Ver b (6*b+1) 0 (k*b) 2,
   Hor b (6*b+1) (2*b) (3*k) (d+s+2)]

theorem aligned (b d s k : ℕ) : ∀ p ∈ grids b d s k, Aligned 3 b p := by
  simp [grids,core,alignH,alignV]

theorem inside (side : b=3*d+1) (s k : ℕ) :
    ∀ p ∈ grids b d s k, Within (3*(k+2)*b+1) (3*b+(3*s+5)) p := by
  rw [show 3*(k+2)*b+1=6*b+1+3*(k*b) by ring]
  simp [grids,core,Within,Hor,Ver,show b*(3*k)=3*(k*b) by ring]
  all_goals omega

set_option maxHeartbeats 1200000 in
theorem separated (side : b=3*d+1) (s k : ℕ) :
    (grids b d s k).Pairwise Apart := by
  simp [grids,core,List.pairwise_cons,Apart,Hor,Ver]
  all_goals omega

/-- The area equality counts tiles without enumerating them. -/
theorem covered (side : b=3*d+1) (s k : ℕ) :
    ((grids b d s k).map Weight).sum =
      ((k+2)*(3*b+(3*s+5))+1)*(3*b) := by
  subst b
  simp [grids,core,Weight,Hor,Ver]
  ring

/-- When J=2 and r=5, the eleven grids alone supply the whole count. -/
theorem eleven (side : b=3*d+1) :
    Cert (6*b+1) (3*b+5) 3 b 11 ((2*(3*b+5)+1)*(3*b)) := by
  have sub : ∀ p ∈ core b d, p ∈ grids b d 0 0 :=
    fun _ hp => List.mem_append_left _ hp
  have cs := (List.pairwise_append.mp (separated side 0 0)).1
  have h := list_cert (core b d)
    (fun p hp => aligned b d 0 0 p (sub p hp))
    (fun p hp => inside side 0 0 p (sub p hp)) cs
  have size := covered side 0 0
  simp [grids,Weight,Hor,Ver] at size
  rw [size] at h
  exact h

/-- Fourteen grid records suffice for the unrestricted lower bound. -/
theorem fourteen (side : b=3*d+1) (hj : 2≤J) (hr : 5≤r) (mod3 : r%3=2) :
    Cert (3*J*b+1) (3*b+r) 3 b 14 ((J*(3*b+r)+1)*(3*b)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r=3*s+5 := ⟨r/3-1,by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, J=k+2 := ⟨J-2,by omega⟩
  rw [← covered side s k]
  exact list_cert _ (aligned b d s k) (inside side s k) (separated side s k)

theorem area_identity (b J r : ℕ) :
    (3*J*b+1)*(3*b+r)=(J*(3*b+r)+1)*(3*b)+r := by ring

/-- The upper bound applies to all real placements. It uses only the
condition that the remainder r is smaller than one tile's area. -/
theorem area_upper (small : r<3*b)
    (p : RealPacks (3*J*b+1) (3*b+r) 3 b n) : n≤J*(3*b+r)+1 := by
  have h := Regions.upper p (by omega)
  rw [area_identity] at h
  by_contra! bad
  have next := Nat.mul_le_mul_right (3*b) bad
  rw [Nat.succ_mul] at next
  omega

/-- Exact decision for the unrestricted branch with J≥2 and r≥5. -/
theorem exact_count (side : b=3*d+1) (hj : 2≤J) (hr : 5≤r)
    (mod3 : r%3=2) (small : r≤b-2) (n : ℕ) :
    RealPacks (3*J*b+1) (3*b+r) 3 b n ↔ n≤J*(3*b+r)+1 :=
  ⟨area_upper (by omega),restrict ((fourteen side hj hr mod3).sound (by decide) (by omega))⟩

#print axioms eleven
#print axioms fourteen
#print axioms area_upper
#print axioms exact_count

end PalletLoading.FiveBlockFamily
