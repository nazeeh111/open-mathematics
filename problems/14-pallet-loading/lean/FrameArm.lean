import FrameTable
import FrameRegions
import ThreeSquares

/-! Exact packing of the rectangular arms used for short side three. -/
namespace PalletLoading.Regions
open Grids Samples Lines

variable {b m k y t : ℕ}

theorem fill_wall (hr : b%3≠0) (h : (b*y%3)*b≤y) : Fill 3 b y := by
  let j := b*y%3
  have e : j*b%3=y%3 := by
    dsimp only [j]
    rw [Nat.mul_mod (b*y%3) b, Nat.mul_mod b y, Nat.mod_mod]
    have w : b%3=1 ∨ b%3=2 := by omega
    rcases w with p|p <;> rw [p] <;> omega
  exact ⟨(y-j*b)/3,j,by change j*b≤y at h; omega⟩

theorem fill_large (hr : b%3≠0) (h : 2*b≤y) : Fill 3 b y :=
  fill_wall hr (le_trans (Nat.mul_le_mul_right _ (show b*y%3≤2 by omega)) h)

private theorem horizontal (m b y : ℕ) : Build (m*b) y 3 b (b*(m*(y%3))) := by
  let z : Box := ⟨0,0,m*b,3*(y/3)⟩
  have f : Within (m*b) y z := by simp [Within,z]; all_goals omega
  have c := one (a:=3) (b:=b) z (Or.inr ⟨dvd_mul_left _ _,dvd_mul_right _ _⟩) f
  refine ⟨1,c.weaken le_rfl ?_⟩
  apply Nat.sub_le_iff_le_add.mpr
  dsimp only [z]
  have eq := Nat.div_add_mod y 3
  apply le_of_eq
  calc
    _ = m*b*(3*(y/3)+y%3) := by rw [eq]
    _ = _ := by ring

private theorem two (br : b%3=2) (yr : y%3=2) (hy : b≤y) :
    Build (2*b) y 3 b b := by
  let z : Box := ⟨0,0,3*(2*b/3),b⟩
  have f : Within (2*b) b z := by simp [Within,z]; all_goals omega
  have c := one (a:=3) (b:=b) z (Or.inl ⟨dvd_mul_right _ _,dvd_refl _⟩) f
  have first : Build (2*b) b 3 b b := by
    refine ⟨1,c.weaken le_rfl ?_⟩
    apply Nat.sub_le_iff_le_add.mpr
    dsimp only [z]
    have eq : 3*(2*b/3)+1=2*b := by omega
    exact le_of_eq (by simpa only [add_mul,one_mul] using
      (congrArg (fun z => z*b) eq.symm : 2*b*b=(3*(2*b/3)+1)*b))
  have other : Build (2*b) (y-b) 3 b 0 :=
    Build.grid (dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero (by omega))
  simpa only [add_zero,Nat.add_sub_of_le hy] using first.above other

def five_list (d : ℕ) : List Box :=
  let b := 3*d+4
  let D := d+1
  [Ver b 0 0 b 1,
   Hor b (3*b) 0 2 D,
   Ver b 0 b (D+1) 1,
   Hor b (3*(D+1)) b 2 D,
   Ver b (9*D+5) (3*D) (2*D) 1,
   Hor b 0 (2*b) 2 D,
   Ver b (2*b) (b+3*D) b 1]

set_option maxHeartbeats 600000 in
private theorem five_base (d : ℕ) :
    Build (5*(3*d+4)) (9*d+11) 3 (3*d+4) (3*d+4) := by
  have ca : ∀ p ∈ five_list d, Aligned 3 (3*d+4) p := by
    simp [five_list,alignH,alignV]
  have cf : ∀ p ∈ five_list d, Within (5*(3*d+4)) (9*d+11) p := by
    simp [five_list,Within,Hor,Ver]
    all_goals omega
  have cs : (five_list d).Pairwise Apart := by
    simp [five_list,List.pairwise_cons,Apart,Hor,Ver]
    all_goals omega
  have area : ((five_list d).map Weight).sum + (3*d+4) = 5*(3*d+4)*(9*d+11) := by
    simp [five_list,Weight,Hor,Ver]
    ring
  exact ⟨_,(list_cert _ ca cf cs).weaken le_rfl (Nat.sub_le_iff_le_add.mpr area.ge)⟩

private theorem five (hb : 3<b) (br : b%3=1) (yr : y%3=2) (hy : 3*b-1≤y) :
    Build (5*b) y 3 b b := by
  have e : b=3*(b/3-1)+4 := by omega
  have h := five_base (b/3-1)
  rw [← e,show 9*(b/3-1)+11=3*b-1 by omega] at h
  have other : Build (5*b) (y-(3*b-1)) 3 b 0 :=
    Build.grid (dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero (by omega))
  simpa only [add_zero,Nat.add_sub_of_le hy] using h.above other

private theorem pad (hy : Fill 3 b y) {n v : ℕ} (h : Build (n*b) y 3 b v)
    (hn : n≤m) (eq : m%3=n%3) : Build (m*b) y 3 b v := by
  have z := h.next (Build.strip hy ((m-n)/3))
  have e : n*b+(m-n)/3*(3*b)=m*b := by
    rw [← mul_assoc,← add_mul]
    congr 1
    omega
  simpa only [e,add_zero] using z

theorem arm (hb : 3<b) (hr : b%3≠0)
    (ok : allow m k (t%3) (b%3)) :
    Build (m*b) (k*b+t) 3 b (b*armLoss m k (t%3) (b%3)) := by
  let y := k*b+t
  have re : yres k (t%3) (b%3) = y%3 := by
    unfold yres y
    rw [Nat.add_mod (k*b) t,Nat.add_mod (k*(b%3)) (t%3),
      Nat.mul_mod k b,Nat.mul_mod k (b%3)]
    simp only [Nat.mod_mod]
  unfold armLoss
  unfold allow at ok
  rw [re] at ok ⊢
  rcases ok with ml|⟨bd,extra⟩
  · rw [show m*(y%3)%3=m*(y%3) by
      rcases (show m=0 ∨ m=1 by omega) with u|u <;> rw [u] <;> omega]
    exact horizontal _ _ _
  have fill : Fill 3 b y := by
    apply fill_wall hr
    rw [Nat.mul_mod b y]
    exact le_trans (Nat.mul_le_mul_right b bd) (Nat.le_add_right _ _)
  let r := m%3
  have res : m*(y%3)%3=(r*(y%3))%3 := by
    rw [Nat.mul_mod m (y%3),Nat.mod_mod]
  rw [res]
  by_cases pair : r=2 ∧ y%3=2
  · rw [pair.1,pair.2,show 2*2%3=1 by decide,mul_one]
    rcases (show b%3=1 ∨ b%3=2 by omega) with br|br
    · obtain ⟨le,depth⟩ := extra ⟨br,pair⟩
      have l := Nat.mul_le_mul_right b depth
      exact pad fill (five hb br pair.2 (by dsimp only [y]; omega)) le pair.1
    · have yl : b≤y := by
        rw [br,pair.2] at bd
        have : 1≤k := bd
        exact le_trans (Nat.le_mul_of_pos_left b this) (Nat.le_add_right _ _)
      exact pad fill (two br pair.2 yl) (by unfold r at pair; omega) pair.1
  · have bound : r*(y%3)<3 := by
      have small : r≤2 := by dsimp [r]; omega
      have cases : r=0 ∨ r=1 ∨ r=2 := by omega
      rcases cases with eq|eq|eq <;> rw [eq] <;> omega
    rw [Nat.mod_eq_of_lt bound]
    exact pad fill (horizontal r b y) (Nat.mod_le _ _) (Nat.mod_mod m 3).symm

#print axioms arm
end PalletLoading.Regions
