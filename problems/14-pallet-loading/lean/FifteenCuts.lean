import SampleLayers

/-! Guillotine dissections. A cut separates two rectangles of equal
height or two of equal width. Empty leaves account for unused space.
First compare the integer cut tree with the grid description. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open Progression AxisChange

inductive Cuts (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | empty (W H : ℕ) : Cuts a b W H 0 0
  | hor : Cuts a b b a 1 0
  | ver : Cuts a b a b 0 1
  | beside {W H U k l K L} :
      Cuts a b W H k l → Cuts a b U H K L → Cuts a b (W+U) H (k+K) (l+L)
  | above {W H V k l K L} :
      Cuts a b W H k l → Cuts a b W V K L → Cuts a b W (H+V) (k+K) (l+L)

variable {W H a b k l U V K L c : ℕ}

theorem Cuts.pad (p : Cuts a b W H k l) (w : W≤U) (h : H≤V) :
    Cuts a b U V k l := by
  have f := (p.beside (.empty (U-W) H)).above (.empty (W+(U-W)) (V-H))
  simpa only [Nat.add_sub_of_le w,Nat.add_sub_of_le h,add_zero] using f

theorem Cuts.across (p : Cuts a b W H k l) (n : ℕ) :
    Cuts a b (n*W) H (n*k) (n*l) := by
  induction n with
  | zero => simpa using Cuts.empty (a:=a) (b:=b) 0 H
  | succ n ih => simpa only [Nat.succ_mul] using ih.beside p

theorem Cuts.up (p : Cuts a b W H k l) (n : ℕ) :
    Cuts a b W (n*H) (n*k) (n*l) := by
  induction n with
  | zero => simpa using Cuts.empty (a:=a) (b:=b) W 0
  | succ n ih => simpa only [Nat.succ_mul] using ih.above p

theorem Cuts.of_grid (p : GridPlan a b W H c k l) : Cuts a b W H k l := by
  induction p with
  | grid o c r =>
    cases o
    · simpa [size,mul_comm r c] using ((Cuts.hor (a:=a) (b:=b)).across c).up r
    · simpa [size,mul_comm r c] using ((Cuts.ver (a:=a) (b:=b)).across c).up r
  | beside _ _ x y => exact x.beside y
  | above _ _ x y => exact x.above y
  | pad _ w h x => exact x.pad w h

theorem Cuts.grid (p : Cuts a b W H k l) : ∃ c, GridPlan a b W H c k l := by
  induction p with
  | empty W H =>
    have z : GridPlan a b 0 0 1 0 0 := by
      simpa [size] using GridPlan.grid (a:=a) (b:=b) false 0 0
    exact ⟨1,z.pad (Nat.zero_le _) (Nat.zero_le _)⟩
  | hor => exact ⟨1,by simpa [size] using GridPlan.grid (a:=a) (b:=b) false 1 1⟩
  | ver => exact ⟨1,by simpa [size] using GridPlan.grid (a:=a) (b:=b) true 1 1⟩
  | beside _ _ x y =>
    obtain ⟨c,g⟩ := x
    obtain ⟨d,h⟩ := y
    exact ⟨c+d,g.beside h⟩
  | above _ _ x y =>
    obtain ⟨c,g⟩ := x
    obtain ⟨d,h⟩ := y
    exact ⟨c+d,g.above h⟩

theorem Cuts.sound (p : Cuts a b W H k l) : RealSplit W H a b k l := by
  obtain ⟨_,g⟩ := p.grid
  exact g.sound

private theorem partition {x y z : ℕ} (h : z≤x+y) :
    ∃ i j, i≤x ∧ j≤y ∧ i+j=z := ⟨min x z,z-min x z,by omega,by omega,by omega⟩

theorem Cuts.keep (p : Cuts a b W H k l) (h : K≤k) (v : L≤l) : Cuts a b W H K L := by
  induction p generalizing K L with
  | empty W H =>
    rw [Nat.eq_zero_of_le_zero h,Nat.eq_zero_of_le_zero v]
    exact .empty _ _
  | hor =>
    rw [Nat.eq_zero_of_le_zero v]
    rcases (show K=0 ∨ K=1 by omega) with z|e
    · rw [z]; exact .empty _ _
    · rw [e]; exact .hor
  | ver =>
    rw [Nat.eq_zero_of_le_zero h]
    rcases (show L=0 ∨ L=1 by omega) with z|e
    · rw [z]; exact .empty _ _
    · rw [e]; exact .ver
  | beside _ _ x y =>
    obtain ⟨i,j,u,w,e⟩ := partition h
    obtain ⟨r,s,f,g,a⟩ := partition v
    rw [← e,← a]
    exact (x u f).beside (y w g)
  | above _ _ x y =>
    obtain ⟨i,j,u,w,e⟩ := partition h
    obtain ⟨r,s,f,g,a⟩ := partition v
    rw [← e,← a]
    exact (x u f).above (y w g)

#print axioms Cuts.of_grid
#print axioms Cuts.grid
#print axioms Cuts.sound
#print axioms Cuts.keep
end PalletLoading.Support.Sampling.Profile.Fifteen
