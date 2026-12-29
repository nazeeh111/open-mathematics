import ProfileJoint
import SampleProgression

/-! For the family 9 by 12t with tiles 3 by 4, both rounded hull tests
become single inequalities. Actual feasibility reduces to two strips. -/

namespace PalletLoading.Support.Sampling.Profile
open AxisChange Progression

variable {H a b P X Y x y t n k l : ℕ}

/-- Exact intercepts give a triangle with no missing corner. -/
theorem Three.pure_axes (ha : 0<a) (hb : 0<b) (left : x*b=H) (right : y*a=H) :
    Three.Hull H a b H P X Y ↔ X*b+Y*a≤P*H := by
  constructor
  · intro h
    obtain ⟨A,ok,le⟩ := h b a
    linarith only [le,Nat.mul_le_mul_left P ok.2]
  intro cost m n
  rcases le_total (n*b) (m*a) with h|h
  · refine ⟨(x,0),⟨(Nat.le_mul_of_pos_right _ hb).trans_eq left,by simp [left]⟩,?_⟩
    dsimp only
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [Nat.mul_le_mul_left m cost,Nat.mul_le_mul_left Y h,
      congrArg (fun z => P*m*z) left]
  · refine ⟨(0,y),⟨Nat.zero_le _,by simp [right]⟩,?_⟩
    dsimp only
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [Nat.mul_le_mul_left n cost,Nat.mul_le_mul_left X h,
      congrArg (fun z => P*n*z) right]

namespace Nine

theorem width : Span 9 4 3 2 3 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro i j fit
  omega

theorem triangle : Triangle 9 3 4 2 3 1 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,width.support,Or.inr rfl⟩

def Sampled (t k l : ℕ) :=
  RealTable 9 (12*t) 3 4 k l ∧ RealTable 9 (12*t) 4 3 l k

def Pass (t k l : ℕ) :=
  4*((2*l+2)/3)+3*k≤24*t ∧ 3*((3*k+1)/2)+4*l≤36*t

theorem sampled : Sampled t k l ↔ Pass t k l := by
  have x : 3*t*4=12*t := by ring
  have y : 4*t*3=12*t := by ring
  rw [Sampled,width.two,Three.pure_axes (by decide) (by decide) x y,
    Three.pure_axes (by decide) (by decide) y x]
  unfold rounded need Pass
  omega

def Fit (t k l x y : ℕ) :=
  l/3≤x ∧ x≤3*t ∧ l/3≤y ∧ y≤3*t ∧ l≤x+y+l/3 ∧
    k≤(12*t-x*4)/3+(12*t-y*4)/3

theorem feasible : RealSplit 9 (12*t) 3 4 k l ↔ ∃ x y, Fit t k l x y := by
  have first : primary 3 1 l=l/3 := by unfold primary need; omega
  have second : ¬(level (12*t) 3 1 (l/3)<12*t/3 ∧
      l/3-secondary (12*t) 3 1 (l/3)<2-1) := by
    unfold secondary level
    omega
  rw [triangle.two_candidates (by decide) rfl]
  dsimp only
  rw [first]
  constructor
  · rintro (⟨u,bounds,space,room⟩|⟨low,gap,_⟩)
    · refine ⟨u 0,u 1,?_⟩
      rw [Fin.sum_univ_two] at room space
      have a := bounds 0
      have b := bounds 1
      unfold spare at room
      unfold Fit
      omega
    · exact False.elim (second ⟨low,gap⟩)
  · rintro ⟨x,y,h⟩
    let u (i : Fin 2) := if i.val=0 then x else y
    unfold Fit at h
    left
    refine ⟨u,?_,?_,?_⟩
    · intro i
      unfold u
      split <;> omega
    · rw [Fin.sum_univ_two]
      change l≤1*(x+y)+l/3
      omega
    · rw [Fin.sum_univ_two]
      exact h.2.2.2.2.2

theorem exact_count (t n : ℕ) : RealPacks 9 (12*t) 3 4 n ↔ n≤9*t := by
  have w : Width 9 3 4 1 2 3 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,width.support⟩
  have eq : wall (12*t) 4 3 3 2=9*t := by
    apply le_antisymm
    · apply (wall_le_iff (by decide) (by decide)).mpr
      intro i j fit
      omega
    · have e := (wall_le_iff (a:=4) (b:=3) (by decide) (by decide)).mp
        (le_refl (wall (12*t) 4 3 3 2))
      have := e (3*t) 0 (by omega)
      omega
  rw [w.exact_count,one_mul,eq]

#print axioms sampled
#print axioms feasible
#print axioms exact_count
end Nine
#print axioms Three.pure_axes
end PalletLoading.Support.Sampling.Profile
