import ProfileGroups
import ProfileMinusBuild

/-! Short certificates when R=mP−1. Shorten the group containing a
strip with the fewest horizontal rows. Above the common horizontal
layers, this entire group needs just one vertical grid. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l p q r s U X : ℕ} {A B C : ℕ × ℕ}

private theorem take_rows {j : ℕ} (low : q=0 ∨ s≤j) :
    q*(j-s)+q*s=q*j := by
  rcases low with z|le
  · simp [z]
  · rw [← mul_add,Nat.sub_add_cancel le]

private theorem other (d : OneLess W a b P R m) (valid : Three.Valid H a b U A)
    (low : q=0 ∨ s≤A.2) :
    GridPlan a b (q*m*a) (H-s*a) 2 (q*(A.2-s)) (q*m*A.1) := by
  rcases low with z|le
  · have t := Three.group (a:=a) (b:=b) (H:=H-s*a) 1 m 0 0 0 (by simp)
    simpa [z] using t
  have fit : A.1*b+(A.2-s)*a≤H-s*a := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right a le
    have := valid.2
    omega
  have t := Three.group 1 m q A.1 (A.2-s) fit
  rw [mul_one,one_mul,max_eq_right d.excess.1.le,← mul_assoc] at t
  exact t

private theorem short_group (d : OneLess W a b P R m)
    (va : Three.Valid H a b U A) (vb : Three.Valid H a b U B) (vc : Three.Valid H a b U C)
    (count : p+q+r=P) (hx : p*A.1+q*B.1+r*C.1=X) (hy : p*A.2+q*B.2+r*C.2=k)
    (space : l+U≤m*X)
    (least : 0<p ∧ (q=0 ∨ A.2≤B.2) ∧ (r=0 ∨ A.2≤C.2)) :
    ∃ c≤7, GridPlan a b W H c k l := by
  have pos := Nat.mul_pos least.1 d.hm
  have cols : p*m-1+1=p*m := Nat.sub_add_cancel pos
  have width : (p*m-1)*a+q*m*a+r*m*a≤W := by
    have e : (p*m-1)+q*m+r*m=R := by
      have t : p*m+q*m+r*m=m*P := by rw [← add_mul,← add_mul,count,mul_comm]
      have := d.rem
      omega
    rw [← add_mul,← add_mul,e]
    exact d.y
  have room : A.1*b≤H-A.2*a := by have := va.2; omega
  have base : A.2*a≤H := (Nat.le_add_left _ _).trans va.2
  have first : GridPlan a b ((p*m-1)*a) (H-A.2*a) 1 0 ((p*m-1)*A.1) :=
    (GridPlan.grid (a:=a) (b:=b) true (p*m-1) A.1).pad le_rfl room
  have top := ((first.beside (other d vb least.2.1)).beside (other d vc least.2.2)).pad
    width le_rfl
  have bottom : GridPlan a b W (A.2*a) 1 (P*A.2) 0 :=
    (GridPlan.grid (a:=a) (b:=b) false P A.2).pad d.x le_rfl
  have hor : P*A.2+(q*(B.2-A.2)+r*(C.2-A.2))=k := by
    linarith only [congrArg (fun x => x*A.2) count,take_rows least.2.1,
      take_rows least.2.2,hy]
  have ver : l≤(p*m-1)*A.1+q*m*B.1+r*m*C.1 := by
    linarith only [space,va.1,congrArg (fun x => x*A.1) cols,congrArg (fun x => m*x) hx]
  have plan := bottom.above top
  rw [Nat.add_sub_of_le base,zero_add,zero_add,hor] at plan
  exact plan.trim_vertical ver

/-- The total includes at most three vertical grids above the common
bottom, two horizontal grids there, one bottom grid and one extra row. -/
theorem OneLess.seven (d : OneLess W a b P R m) :
    RealSplit W H a b k l ↔ ∃ c≤7, GridPlan a b W H c k l := by
  refine ⟨fun pack => ?_,fun ⟨_,_,g⟩ => g.sound⟩
  obtain ⟨u,v,fit,tot,room⟩ := d.necessary pack
  let X := ∑ i, u i
  let U := m*X-l
  have valid (i) : Three.Valid H a b U (u i,v i) :=
    ⟨by unfold U X; have := room i; omega,fit i⟩
  have space : l+U≤m*X := by
    have fit := room ⟨0,d.hp⟩
    unfold U X
    omega
  obtain ⟨A,B,C,p,q,r,va,vb,vc,sum,hx,hy⟩ := Three.from_profiles d.ha d.hp u v valid
  rw [mul_one] at sum
  rw [one_mul] at hx hy
  rw [tot] at hy
  have choose :
      (0<p ∧ (q=0 ∨ A.2≤B.2) ∧ (r=0 ∨ A.2≤C.2)) ∨
      (0<q ∧ (r=0 ∨ B.2≤C.2) ∧ (p=0 ∨ B.2≤A.2)) ∨
      (0<r ∧ (p=0 ∨ C.2≤A.2) ∧ (q=0 ∨ C.2≤B.2)) := by
    have := d.hp
    omega
  rcases choose with best|best|best
  · exact short_group d va vb vc sum hx hy space best
  · exact short_group d vb vc va (by omega) (by omega) (by omega) space best
  · exact short_group d vc va vb (by omega) (by omega) (by omega) space best

#print axioms OneLess.seven
end PalletLoading.Support.Sampling.Profile
