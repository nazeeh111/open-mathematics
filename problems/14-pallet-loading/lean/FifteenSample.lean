import ProfileJoint
import SampleProgression

/-! All sampled splits for 3 by 5 tiles in a pallet of height 13
and width 15g. There are ten possible remainders for the number of
vertical tiles after removing complete 15 by 13 blocks. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open AxisChange Progression

variable {g k l P R X Y q j n : ℕ}

theorem widths (hg : 0<g) : Span (15*g) 5 3 (3*g) (5*g) := by
  refine ⟨by decide,by decide,by omega,by omega,by omega,by omega,?_⟩
  intro x y fit
  linarith only [Nat.mul_le_mul_right g fit]

theorem exact_count (hg : 0<g) (n : ℕ) : RealPacks (15*g) 13 3 5 n ↔ n≤13*g := by
  have w : Width (15*g) 3 5 g 3 5 := by
    refine ⟨by decide,by decide,hg,by decide,by decide,by decide,by omega,by omega,?_⟩
    intro x y fit
    omega
  rw [w.exact_count,show wall 13 5 3 5 3=13 by decide,mul_comm g 13]

theorem polygon : Three.Hull 13 3 5 13 P X Y ↔ X≤2*P ∧ 3*X+2*Y≤8*P := by
  constructor
  · intro h
    obtain ⟨A,va,x⟩ := h 1 0
    obtain ⟨B,vb,y⟩ := h 3 2
    have cap : A.1≤2 := by have := va.2; omega
    have line : 3*B.1+2*B.2≤8 := by have := vb.2; omega
    exact ⟨by linarith only [x,Nat.mul_le_mul_left P cap],
      by linarith only [y,Nat.mul_le_mul_left P line]⟩
  rintro ⟨cap,line⟩ m n
  rcases le_total (2*m) (3*n) with a|a
  · refine ⟨(0,4),by unfold Three.Valid; decide,?_⟩
    dsimp only
    linarith only [Nat.mul_le_mul_right X a,Nat.mul_le_mul_left n line]
  · refine ⟨(2,1),by unfold Three.Valid; decide,?_⟩
    dsimp only
    have e := Nat.sub_add_cancel a
    linarith only [Nat.mul_le_mul_left (2*m-3*n) cap,Nat.mul_le_mul_left n line,
      congrArg (fun x => x*X) e,congrArg (fun x => x*P) e]

private theorem exchange {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    Three.Hull 13 a b 13 P X Y ↔ Three.Hull 13 b a 13 P Y X := by
  constructor
  · intro h m n
    obtain ⟨A,v,t⟩ := h n m
    have cap : A.2≤13 := (Nat.le_mul_of_pos_right _ ha).trans ((Nat.le_add_left _ _).trans v.2)
    refine ⟨(A.2,A.1),⟨cap,?_⟩,?_⟩
    · exact (add_comm _ _).trans_le v.2
    · dsimp only
      rwa [add_comm,add_comm (m*A.2)]
  · intro h m n
    obtain ⟨A,v,t⟩ := h n m
    have cap : A.2≤13 := (Nat.le_mul_of_pos_right _ hb).trans ((Nat.le_add_left _ _).trans v.2)
    refine ⟨(A.2,A.1),⟨cap,?_⟩,?_⟩
    · exact (add_comm _ _).trans_le v.2
    · dsimp only
      rwa [add_comm,add_comm (m*A.2)]

private theorem simplify (hg : 0<g) (hr : 0<R) :
    rounded (P*g) (R*g) k=need R (k*P) 0 := by
  have e (c : ℕ) : rounded (P*g) (R*g) k≤c ↔ need R (k*P) 0≤c := by
    rw [rounded_le (Nat.mul_pos hr hg),need_le hr,add_zero,
      ← mul_assoc,mul_right_comm R g c]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h hg,Nat.mul_le_mul_right _⟩
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

def Sampled (g k l : ℕ) :=
  RealTable (15*g) 13 3 5 k l ∧ RealTable (15*g) 13 5 3 l k

def debt (j : ℕ) := (3*((3*j+4)/5)+1)/2

theorem rows (hg : 0<g) :
    Sampled g k l ↔
    l≤10*g ∧ 3*((3*l+4)/5)+2*k≤24*g ∧ 3*l+2*((5*k+2)/3)≤40*g := by
  rw [Sampled,(widths hg).two,polygon,← exchange (a:=3) (b:=5) (by decide) (by decide),
    polygon,simplify hg (by decide),simplify hg (by decide)]
  unfold need
  simp only [Nat.sub_zero,mul_comm l 3,mul_comm k 5,show (5:ℕ)-1=4 by rfl,show (3:ℕ)-1=2 by rfl]
  omega

/-- The second row is redundant after rounding the first row. -/
theorem sampled (hg : 0<g) (hj : j<10) :
    Sampled g k (10*q+j) ↔ 10*q+j≤10*g ∧ k+9*q+debt j≤12*g := by
  rw [rows hg]
  unfold debt
  have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases c with e|e|e|e|e|e|e|e|e|e <;> subst j <;> omega

theorem necessary (hg : 0<g) (hj : j<10)
    (p : RealSplit (15*g) 13 3 5 k (10*q+j)) :
    10*q+j≤10*g ∧ k+9*q+debt j≤12*g :=
  (sampled hg hj).mp (p.tables (by decide) (by decide))

#print axioms widths
#print axioms exact_count
#print axioms polygon
#print axioms rows
#print axioms sampled
#print axioms necessary
end PalletLoading.Support.Sampling.Profile.Fifteen
