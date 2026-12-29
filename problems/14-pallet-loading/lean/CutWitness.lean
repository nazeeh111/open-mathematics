import ChainArithmetic
import CutData

/-! Two moves attain the restricted maximum without any preceding cuts.
This file verifies their exact capacity directly through the executable
reader, including its Euclidean arithmetic and both checked budgets. -/

namespace PalletLoading.Cuts
open ChainRuns ChainOrder

variable {b d r J W H u k : ℕ}

private def backwards (d : ℕ) : Move := (d,2)
private def forwards (d : ℕ) : Move := (↑(d+1 : ℕ),0)

def twoRuns (d : ℕ) : List Run :=
  [⟨backwards d,1,none⟩,⟨forwards d,1,none⟩]

def twoMoveProgram (W H d : ℕ) : List Node := [⟨W,H,twoRuns d,false⟩]

theorem Side.gcd (s : Side b) : Nat.gcd 3 b=1 := by
  rw [Nat.gcd_rec,s.residue]
  decide

private theorem budgets (s : Side b) (d k : ℕ) :
    budgetsOK 3 b (2*d+1+b*k) 2 (twoRuns d)=true := by
  have zero (j : ℕ) : charge b j=0 := by
    exact Nat.eq_zero_of_le_zero ((charge_le s.pos _ _).mpr (by omega))
  have a : charge 3 2=0 := by decide
  have c : charge 3 0=0 := by decide
  simp only [budgetsOK,wallOK,twoRuns,total,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,peak,adjusted,backwards,forwards,zero,a,c,Nat.cast_zero,
    mul_zero,add_zero,one_mul,Int.toNat_natCast,max_self,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,Nat.mod_eq_zero_of_dvd ⟨k,by omega⟩⟩,by decide⟩

/-- Signed dimensions (-1,r-b) and (2,b+r) leave a total of H vacant
cells. Neither gap needs a reference to another node. -/
private theorem cost (side : b=3*d+1) (eq : u*3=b+r)
    (small : r≤b) (wide : 2≤W) (tall : H=3*b+r) :
    (twoRuns d).all (runOK 3 b W H 1 u [])=true ∧
      loss 3 b 1 u [] (twoRuns d)=H ∧ nodeDepth [] (twoRuns d)=1 := by
  have x : width 3 b 1 (backwards d)=1 := by simp only [width,backwards];omega
  have y : height 3 b u (backwards d)=b-r := by simp only [height,backwards];omega
  have z : width 3 b 1 (forwards d)=2 := by simp only [width,forwards];omega
  have t : height 3 b u (forwards d)=b+r := by simp only [height,forwards];omega
  have a : runOK 3 b W H 1 u [] ⟨backwards d,1,none⟩ = true := by
    simp only [runOK,childValue,childOK,x,y,Bool.and_true,decide_eq_true_eq,zero_mul]
    refine ⟨by decide,by omega,by omega,by omega,?_,Nat.zero_le _⟩
    apply mul_nonneg_of_nonpos_of_nonpos <;> simp only [backwards] <;> omega
  have c : runOK 3 b W H 1 u [] ⟨forwards d,1,none⟩ = true := by
    simp only [runOK,childValue,childOK,z,t,Bool.and_true,decide_eq_true_eq,zero_mul]
    refine ⟨by decide,by omega,by omega,by omega,?_,Nat.zero_le _⟩
    apply mul_nonneg <;> simp only [forwards] <;> omega
  refine ⟨by simp [twoRuns,a,c],?_,rfl⟩
  simp only [loss,twoRuns,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    fee,childValue,x,y,z,t,zero_mul,Nat.sub_zero,one_mul,add_zero]
  omega

private theorem receipt (s : Side b) (side : b=3*d+1) (mod3 : r%3=2)
    (small : r≤b-2) (w : W=3*(k+1)*b+1) (h : H=3*b+r) :
    evaluate (sides 3 b) [] ⟨W,H,twoRuns d,false⟩=some ⟨W,H,(k+1)*H,1⟩ := by
  let u := (b+r)/3
  let R := 2*d+1+b*k
  have big := s.big
  have m := s.residue
  have yu : u*3=b+r := by unfold u;omega
  have smallU : u<b := by omega
  have wide : 2≤W := by
    have := Nat.le_mul_of_pos_left b (show 0<3*(k+1) by omega)
    omega
  have sw : W=1*b+3*R := by unfold R;rw [w,side];ring
  have sh : H=u*3+b*2 := by omega
  have st := sides_identity (show Nat.Coprime 3 b from s.gcd)
  rw [split_exact (v:=⟨W,H,twoRuns d,false⟩) (f:=1) (d:=u) (R:=R) (T:=2)
    st (by decide : 1<3) smallU sw sh]
  change inspect 3 b W H 1 u R 2 [] (twoRuns d)=_
  obtain ⟨good,empty,depth⟩ := cost side yu (by omega) wide h
  have used : W*H-H=(k+1)*H*(3*b) := by
    rw [show W*H=(k+1)*H*(3*b)+H by rw [w];ring,Nat.add_sub_cancel]
  have multiple : (W*H-H)%(3*b)=0 := by
    rw [used]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  have count : (W*H-H)/(3*b)=(k+1)*H := by
    rw [used,Nat.mul_div_cancel _ (by omega)]
  simp only [inspect]
  rw [if_pos]
  · rw [empty,count,depth]
  · simp only [Bool.and_eq_true,decide_eq_true_eq,empty]
    exact ⟨⟨⟨⟨by decide,s.pos,by decide,smallU,sw,sh⟩,good⟩,budgets s d k⟩,
      Nat.le_mul_of_pos_left _ (by omega),multiple⟩

/-- The verifier reads the two runs as a single node of depth one. -/
theorem read_pair (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (mod3 : r%3=2) (small : r≤b-2) :
    let W := 3*J*b+1
    let H := 3*b+r
    read W H 3 b (twoMoveProgram W H d)=some ⟨W,H,J*H,1⟩ := by
  have s : Side b := ⟨by omega,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, J=k+1 := ⟨J-1,by omega⟩
  intro W H
  have ww : 0<W := by unfold W;omega
  have hh : 0<H := by unfold H;omega
  have le : 3≤b := by omega
  have step := receipt (W:=W) (H:=H) (k:=k) s side mod3 small rfl rfl
  rw [ChainRuns.read,min_eq_left le,max_eq_right le,twoMoveProgram,ChainRuns.replay]
  simp only [ww,hh,le_refl,and_self,if_true,Bool.false_eq_true,if_false,step,ChainRuns.replay]
  rfl

/-- Exact Boolean outcome, including positivity and the optional depth
limit, for this explicit one-node program. -/
theorem pair_accepts (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (mod3 : r%3=2) (small : r≤b-2) (n : ℕ) (limit : Option ℕ) :
    let W := 3*J*b+1
    let H := 3*b+r
    verify W H 3 b n (twoMoveProgram W H d) limit=true ↔
      0<n ∧ n≤J*H ∧ (∀ k, limit=some k → 1≤k) := by
  intro W H
  have s : Side b := ⟨by omega,by omega⟩
  have ww : 0<W := by unfold W;omega
  have hh : 0<H := by unfold H;omega
  have pass : read W H 3 b (twoMoveProgram W H d)=some ⟨W,H,J*H,1⟩ :=
    read_pair side hd hj mod3 small
  cases limit <;> simp [verify,s.gcd,accept,pass,ww,hh,s.pos,and_assoc]

#print axioms read_pair
#print axioms pair_accepts
end PalletLoading.Cuts
