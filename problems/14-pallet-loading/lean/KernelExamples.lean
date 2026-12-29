import KernelReader
import ThreeSquares

/-! The two-vacancy family. A single concrete list of eleven grids
witnesses every request through the signed-coordinate equivalence. -/

namespace PalletLoading.Waste.Two
open Lines Grids

def layout : List Box :=
  [⟨0,0,36,25⟩,⟨0,25,20,42⟩,⟨20,25,6,5⟩,⟨20,30,5,12⟩,
   ⟨20,42,36,25⟩,⟨25,31,6,5⟩,⟨25,36,5,6⟩,⟨26,25,5,6⟩,
   ⟨30,37,6,5⟩,⟨31,25,5,12⟩,⟨36,0,20,42⟩]

set_option maxHeartbeats 1200000 in
theorem eleven : Cert 56 67 5 6 11 (125*(5*6)) := by
  have a : ∀ p∈layout, Aligned 5 6 p := by simp [layout,Aligned]
  have b : ∀ p∈layout, Within 56 67 p := by simp [layout,Within]
  have c : layout.Pairwise Apart := by simp [layout,List.pairwise_cons,Apart]
  have e : (layout.map Samples.Weight).sum=125*(5*6) := by decide
  rw [← e]
  exact Samples.list_cert _ a b c

def width (t : ℕ) := 2*t^2+t+1
def height (t : ℕ) := 2*t^2+3*t+2
def tiles (t : ℕ) := 4*t^2+4*t+5

theorem area (t : ℕ) : width t*height t=tiles t*(t*(t+1))+2 := by
  unfold width height tiles
  ring

theorem change {t : ℕ} (ht : 5≤t) :
    RealPacks (width t) (height t) t (t+1) (tiles t) ↔ RealPacks 56 67 5 6 125 := by
  have gap : Farey.Window (2*(2:ℤ)) 1 t 0 1 1 4 := by
    constructor <;> first | decide | simp <;> omega
  have agree : Agree 2 1 t 1 5 := gap.agree (by decide)
  have det : (1:ℤ)*(t+1:ℕ)-1*t=1 := by push_cast; ring
  have link : Link 2 t (t+1) 5 6 1 1 1 1 :=
    ⟨by omega,by omega,by decide,by decide,det,by decide,agree,
      agree.adjacent (by omega) (by decide) (by omega) (by decide) det (by decide)⟩
  have x : Moves 2 t (t+1) 5 6 1 1 (width t) 56 := by
    refine ⟨1,2,2,by decide,by decide,by decide,by decide,?_,by decide⟩
    unfold width pair
    push_cast
    ring
  have y : Moves 2 t (t+1) 5 6 1 1 (height t) 67 := by
    refine ⟨2,1,2,by decide,by decide,by decide,by decide,?_,by decide⟩
    unfold height pair
    push_cast
    ring
  exact link.equivalent (by decide) x y (area t) (by decide)

theorem exact_count {t : ℕ} (ht : 5≤t) (n : ℕ) :
    RealPacks (width t) (height t) t (t+1) n ↔ n≤tiles t := by
  refine ⟨?_,Samples.restrict ((change ht).mpr (eleven.sound (by decide) (by decide)))⟩
  intro p
  by_contra bad
  have high := Regions.upper p (by omega)
  rw [area] at high
  have cost := Nat.mul_le_mul_right (t*(t+1)) (show tiles t+1≤n by omega)
  rw [add_mul,one_mul] at cost
  have size : t≤t*(t+1) := Nat.le_mul_of_pos_right t (Nat.succ_pos t)
  omega

theorem opening (n : ℕ) : RealPacks 20101 20302 100 101 n ↔ n≤40405 :=
  exact_count (by decide : 5≤100) n

theorem word : ∃ w : List Word.Letter, w.length=127 ∧ Word.check 56 67 5 6 125 2 w=true :=
  Word.complete (K:=2) (by decide) (by decide) (by decide) (eleven.sound (by decide) (by decide))

#print axioms eleven
#print axioms change
#print axioms exact_count
#print axioms opening
#print axioms word
end PalletLoading.Waste.Two
