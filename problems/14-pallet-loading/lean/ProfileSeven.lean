import ProfileDecision

/-! Seven grids also suffice when R=mP+1. Move the common vertical
levels of all three groups to the bottom. This can increase the
vertical capacity. Trim it once, after all groups are assembled. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression AxisChange

variable {W H a b P R m k l s p q r U X : ℕ} {A B C : ℕ × ℕ}

private theorem shortened (m s i j count : ℕ)
    (le : s≤i) (fit : i*b+j*a≤H) :
    GridPlan a b (count*max b (m*a)) (H-s*b) 2 (count*j) (count*m*(i-s)) := by
  have e : (i-s)*b+j*a≤H-s*b := by
    have := Nat.mul_le_mul_right b le
    rw [Nat.sub_mul]
    omega
  simpa only [one_mul,mul_one] using Three.group 1 m count (i-s) j e

private theorem common (d : Triangle W a b P R m) (space : s*b≤H)
    (va : Three.Valid (H-s*b) a b U A) (vb : Three.Valid (H-s*b) a b U B)
    (vc : Three.Valid (H-s*b) a b U C)
    (count : p+q+r=P) (hx : p*A.1+q*B.1+r*C.1=X) (hy : p*A.2+q*B.2+r*C.2=k)
    (slots : l≤s*R+m*X) (low : A.1≤B.1 ∧ A.1≤C.1) :
    ∃ z≤7, GridPlan a b W H z k l := by
  let w := max b (m*a)
  have base : m*P≤R := by have := d.rem; omega
  have wide : p*w+q*w+r*w≤W := by
    rw [← add_mul,← add_mul,count]
    unfold w
    rcases le_total b (m*a) with le|le
    · rw [max_eq_right le,← mul_assoc,mul_comm P m]
      exact (Nat.mul_le_mul_right a base).trans d.y
    · rw [max_eq_left le]
      exact d.x
  have first : GridPlan a b (p*w) (H-s*b-A.1*b) 1 (p*A.2) 0 := by
    have room : A.2*a≤H-s*b-A.1*b := by have := va.2; omega
    exact (GridPlan.grid (a:=a) (b:=b) false p A.2).pad
      (Nat.mul_le_mul_left p (le_max_left _ _)) room
  have second := shortened m _ _ _ q low.1 vb.2
  have third := shortened m _ _ _ r low.2 vc.2
  have top := ((first.beside second).beside third).pad wide le_rfl
  have bottom : GridPlan a b W ((s+A.1)*b) 1 0 (R*(s+A.1)) :=
    (GridPlan.grid (a:=a) (b:=b) true R (s+A.1)).pad d.y le_rfl
  have height : (s+A.1)*b+(H-s*b-A.1*b)=H := by
    have := va.2
    rw [add_mul]
    omega
  have enough : l≤R*(s+A.1)+(q*m*(B.1-A.1)+r*m*(C.1-A.1)) := by
    have eb := congrArg (fun x => q*m*x) (Nat.sub_add_cancel low.1)
    have ec := congrArg (fun x => r*m*x) (Nat.sub_add_cancel low.2)
    linarith only [eb,ec,slots,Nat.mul_le_mul_right A.1 base,
      congrArg (fun x => m*A.1*x) count,congrArg (fun x => m*x) hx]
  have plan := bottom.above top
  rw [height,zero_add,zero_add,hy] at plan
  exact plan.trim_vertical enough

theorem Triangle.seven_all (d : Triangle W a b P R m) :
    RealSplit W H a b k l ↔ ∃ c≤7, GridPlan a b W H c k l := by
  refine ⟨fun pack => ?_,fun ⟨_,_,g⟩ => g.sound⟩
  obtain ⟨s,_,space,_,u,v,fit,tot,slots,_⟩ := d.necessary pack
  have valid (i) : Three.Valid (H-s*b) a b H (u i,v i) :=
    ⟨(Nat.le_mul_of_pos_right _ d.hb).trans
      ((Nat.le_add_right _ _).trans ((fit i).trans (Nat.sub_le _ _))),fit i⟩
  obtain ⟨A,B,C,p,q,r,va,vb,vc,sum,hx,hy⟩ := Three.from_profiles d.ha d.hp u v valid
  rw [mul_one] at sum
  rw [one_mul] at hx hy
  rw [tot] at hy
  have choose : (A.1≤B.1 ∧ A.1≤C.1) ∨ (B.1≤C.1 ∧ B.1≤A.1) ∨
      (C.1≤A.1 ∧ C.1≤B.1) := by omega
  rcases choose with low|low|low
  · exact common d space va vb vc sum hx hy slots low
  · exact common (p:=q) (q:=r) (r:=p) d space vb vc va (by omega) (by omega) (by omega) slots low
  · exact common (p:=r) (q:=p) (r:=q) d space vc va vb (by omega) (by omega) (by omega) slots low

theorem seven (ha : 0<a) (ab : a≤b) (wide : b≤W)
    (f : FitsInto W b a (W/b*(W/a)) (W/a) (W/b))
    (rem : Supported (W/b) (W/a)) :
    RealSplit W H a b k l ↔ ∃ c≤7, GridPlan a b W H c k l := by
  let P := W/b
  let R := W/a
  have hb := ha.trans_le ab
  have hp : 0<P := (Nat.le_div_iff_mul_le hb).mpr (by simpa using wide)
  have le : P≤R := (Nat.le_div_iff_mul_le ha).mpr
    ((Nat.mul_le_mul_left P ab).trans (Nat.div_mul_le_self W b))
  have hm : 0<R/P := (Nat.le_div_iff_mul_le hp).mpr (by simpa using le)
  have decomp : R/P*P+R%P=R := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have x : P*b≤W := Nat.div_mul_le_self W b
  have y : R*a≤W := Nat.div_mul_le_self W a
  change Supported P R at rem
  rcases rem with zero|one|last
  · exact (show Triangle W a b P R (R/P) from
      ⟨ha,hb,hp,hm,x,y,f,Or.inl (by omega)⟩).seven_all
  · exact (show Triangle W a b P R (R/P) from
      ⟨ha,hb,hp,hm,x,y,f,Or.inr (by omega)⟩).seven_all
  · exact (show OneLess W a b P R (R/P+1) from
      ⟨ha,hb,hp,hp.trans_le le,Nat.succ_pos _,x,y,f,by rw [add_mul,one_mul]; omega⟩).seven

#print axioms Triangle.seven_all
#print axioms seven
end PalletLoading.Support.Sampling.Profile
