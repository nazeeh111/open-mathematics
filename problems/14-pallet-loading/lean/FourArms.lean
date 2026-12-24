import PacketBridge
import ThreeSquares
import Normalize

/-! A four-grid optimum that depends on order even when the
aggregate incidences admit a solution. -/
namespace PalletLoading.FourArms
open Lines Grids Samples

def long (d : ℕ) := 11*d+4
def tall (d : ℕ) := 6*long d+7
def width (d j : ℕ) := 88*d+30+11*(long d*j)
def amount (d j : ℕ) := 48*d+20+j*tall d

theorem exclude (d j : ℕ) (hd : 1 ≤ d) :
    ¬ RealPacks (width d j) (tall d) 11 (long d) (amount d j+1) := by
  intro pack
  obtain ⟨Z,g⟩ := integer_boxes pack
  have big : 15 ≤ long d := by unfold long; omega
  have w : long d ≤ width d j := by unfold width long; omega
  have q : width d j + 2 = (8+11*j)*long d := by unfold width long; ring
  have m : width d j = 8+11*(8*d+2+long d*j) := by unfold width; ring
  have nt : amount d j + 1 = (8+11*j)*(d+1)+5*(8*d+2+long d*j)+3 :=
    by unfold amount tall long; ring
  have area : width d j * tall d = (amount d j+1)*(11*long d)+(5*long d-14) := by
    have rem : 5*long d-14=55*d+6 := by unfold long; omega
    rw [rem]
    unfold width amount tall long
    ring
  exact PacketBridge.exclude g big (show long d=11*d+4 from rfl) rfl w q m nt area

def boxes (d j : ℕ) : List Box :=
  let b := long d
  let x := 11*(b*j)
  [⟨0,0,6*b+x,11*(d+1)⟩, ⟨6*b+x,0,11*(2*d),b*2⟩,
   ⟨11*(6*d+2)+x,b*2,b*2,11*(4*d+2)⟩,
   ⟨0,11*(d+1),11*(6*d+2)+x,b*5⟩]

set_option maxHeartbeats 1300000 in
theorem lower (d j : ℕ) (hd : 1 ≤ d) :
    RealPacks (width d j) (tall d) 11 (long d) (amount d j) := by
  have h : long d ∣ 11*(long d*j) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have al : ∀ x ∈ boxes d j, Aligned 11 (long d) x := by
    simp only [boxes,List.mem_cons,List.not_mem_nil,or_false]
    intro x hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨dvd_add (dvd_mul_left _ _) h,dvd_mul_right _ _⟩
    · exact Or.inl ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
    · exact Or.inr ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
    · exact Or.inl ⟨dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _),dvd_mul_right _ _⟩
  have fit : ∀ x ∈ boxes d j, Within (width d j) (tall d) x := by
    simp [boxes,Within,width,tall,long]
    all_goals omega
  have sep : (boxes d j).Pairwise Apart := by
    unfold boxes
    apply List.Pairwise.cons
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr (Or.inl (by dsimp [long]; omega)))
      · exact Or.inr (Or.inr (Or.inl (by simp)))
    apply List.Pairwise.cons
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact Or.inr (Or.inl (by dsimp [long]; omega))
    apply List.Pairwise.cons
    · intro x hx
      rw [List.mem_singleton] at hx
      subst x
      exact Or.inr (Or.inl (by simp))
    simp
  have c := list_cert _ al fit sep
  have cnt : ((boxes d j).map Weight).sum=amount d j*(11*long d) := by
    simp only [boxes,Weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,amount,tall,long]
    ring
  rw [cnt] at c
  exact c.sound (by decide) (by unfold long; omega)

theorem sharp (d j n : ℕ) (hd : 1≤d) :
    RealPacks (width d j) (tall d) 11 (long d) n ↔ n≤amount d j := by
  refine ⟨fun f => ?_,fun h => Samples.restrict (lower d j hd) h⟩
  by_contra! bad
  exact exclude d j hd (Samples.restrict f (by omega))

theorem original (A B a b n d j g : ℕ) (hg : 0<g) (da : g ∣ a) (db : g ∣ b)
    (w : A/g=width d j) (h : B/g=tall d) (x : a/g=11) (y : b/g=long d) (hd : 1≤d) :
    RealPacks A B a b n ↔ n≤amount d j := by
  rw [normalize_factor hg da db,w,h,x,y]
  exact sharp d j n hd

theorem example118 (n : ℕ) : RealPacks 118 97 11 15 n ↔ n≤68 :=
  sharp 1 0 n (by decide)

#print axioms exclude
#print axioms lower
#print axioms sharp
#print axioms original
#print axioms example118

end PalletLoading.FourArms
