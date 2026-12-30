import KernelScope

/-! The concrete kernel can leave a YES instance whose shortest accepted
code has quartic length in the normalized waste. The instance itself
admits three grids. This is a property of this verifier, not a lower
bound on arbitrary YES certificates. -/
namespace KernelReferee
open PalletLoading PalletLoading.Waste PalletLoading.Regions PalletLoading.Grids

def hard (a : ℕ) : Board :=
  let t := 30*a-1
  let p := a*(a+1)
  ⟨t*p+a,t*p+1,a,a+1,t*t*p+t*(a+1)⟩

theorem witness {a : ℕ} (ha : 2≤a) :
    let P := hard a
    P.Fits ∧ P.W*P.H=P.n*(P.a*P.b)+a := by
  let t := 30*a-1
  let p := a*(a+1)
  have ht : 0<t := by unfold t; omega
  have cost : (t*p+a)*(t*p+1)=(t*t*p+t*(a+1))*p+a := by unfold p; ring
  have f : Fill a (a+1) (t*p+1) := by
    have e : t*(a+1)=t*(a+1)-1+1 :=
      (Nat.sub_add_cancel (Nat.mul_pos ht (Nat.succ_pos a))).symm
    refine ⟨t*(a+1)-1,1,?_⟩
    calc
      t*p+1 = t*(a+1)*a+1 := by unfold p; ring
      _ = (t*(a+1)-1+1)*a+1 := congrArg (fun u => u*a+1) e
      _ = _ := by ring
  have side : Build a (t*p+1) a (a+1) a := by
    unfold Build
    rw [mul_add,mul_one,Nat.add_sub_cancel]
    have div : a+1 ∣ t*p := ⟨t*a,by unfold p; ring⟩
    exact ⟨1,Grids.one ⟨0,0,a,t*p⟩ (Or.inl ⟨dvd_rfl,div⟩) ⟨by simp,by simp⟩⟩
  have full : Build (t*p+a) (t*p+1) a (a+1) a := by
    simpa only [zero_add] using (Build.strip f t).next side
  exact ⟨built (by omega : 0<a) (Nat.succ_pos a) cost full,cost⟩

theorem unchanged {a : ℕ} (ha : 2≤a) :
    let P := hard a
    parameter P.W P.H P.a P.b P.n=a ∧
    kernel P.W P.H P.a P.b P.n=Outcome.search P := by
  let t := 30*a-1
  let p := a*(a+1)
  let P := hard a
  have pos : 0<a := by omega
  have ha' : 0<P.a := pos
  have hb' : 0<P.b := Nat.succ_pos a
  have hab : P.a≤P.b := Nat.le_succ a
  have diff : P.a≠P.b := Nat.ne_of_lt (Nat.lt_succ_self a)
  have cop : P.a.gcd P.b=1 := by
    change a.gcd (a+1)=1
    rw [add_comm a 1,Nat.gcd_add_self_right,Nat.gcd_one_right]
  have norm : normal P.W P.H P.a P.b P.n=P := by
    simp only [normal,cop,Nat.div_one,min_eq_left hab,max_eq_right hab]
  have fit : P.Fits := (witness ha).1
  have area : P.W*P.H=P.n*(P.a*P.b)+a := (witness ha).2
  have k : slack P=a := by unfold slack; rw [area]; omega
  have ht : 3≤t := by unfold t; omega
  have nn : 0<P.n := (Nat.mul_pos (show 0<t by omega) (Nat.succ_pos a)).trans_le
    (Nat.le_add_left _ (t*t*p))
  have ok : P.Ok a := by
    have e := ready (A:=P.W) (B:=P.H) ha' hb' nn
    rw [norm,k] at e
    exact e fit
  have test : Lines.bar P.W P.H P.a ≤ a ∧ Lines.bar P.W P.H P.b ≤ a :=
    ⟨Lines.bar_lower fit area (Or.inl rfl) ha',Lines.bar_lower fit area (Or.inr rfl) hb'⟩
  have small : P.b≤2*a := by change a+1≤_; omega
  have hw : P.H≤P.W := Nat.add_le_add_left (show 1≤a by omega) _
  have tall : 3*(P.a*P.b)≤P.H :=
    (Nat.mul_le_mul_right p ht).trans (Nat.le_succ _)
  have ord : P.sort=P := by rw [Board.sort,max_eq_left hw,min_eq_right hw]
  have long : ¬P.Long := by
    have extra : a<p := by
      unfold p
      rw [mul_add,mul_one]
      have h := Nat.mul_pos pos pos
      omega
    have limit : P.W/(P.a*P.b)<30*P.a := by
      change (t*p+a)/p<30*a
      apply (Nat.div_lt_iff_lt_mul (pos.trans extra)).mpr
      rw [show 30*a=t+1 by unfold t; omega,add_mul,one_mul]
      omega
    have other : P.H/(P.a*P.b)<30*P.a := (Nat.div_le_div_right hw).trans_lt limit
    intro h
    exact h.2.2.elim (not_le_of_gt limit) (not_le_of_gt other)
  have noeasy : ¬P.Easy a := fun h => long (h.resolve_left diff).1
  change parameter P.W P.H P.a P.b P.n=a ∧ kernel P.W P.H P.a P.b P.n=Outcome.search P
  constructor
  · rw [parameter,norm,k,max_eq_right pos]
  rw [kernel,norm,calculate]
  rw [k,if_pos ok,if_neg pos.ne',if_pos test,Plan.outcome,Plan.result,if_pos small,
    ord,Board.cut,if_neg noeasy,if_neg long,if_pos tall]

theorem cost {a : ℕ} (ha : 2≤a) :
    let P := hard a
    P.Fits ∧ parameter P.W P.H P.a P.b P.n=a ∧ 29*a^2 ≤ P.H/P.a ∧
    (∃ c, verify P.W P.H P.a P.b P.n c=true) ∧
    ∀ c, verify P.W P.H P.a P.b P.n c=true →
      c.length=2*(P.n+a) ∧ 1682*a^4≤c.length := by
  let P := hard a
  let t := 30*a-1
  let p := a*(a+1)
  have fit : P.Fits := (witness ha).1
  have k : parameter P.W P.H P.a P.b P.n=a := (unchanged ha).1
  have ht : 29*a≤t := by unfold t; omega
  have hp : a*a≤p := Nat.mul_le_mul_left _ (Nat.le_succ a)
  have count : 841*a^4≤P.n := by
    calc
      _ = (29*a)*(29*a)*(a*a) := by ring
      _ ≤ t*t*p := Nat.mul_le_mul (Nat.mul_le_mul ht ht) hp
      _ ≤ P.n := Nat.le_add_right _ _
  have height : 29*a^2≤P.H/P.a := by
    apply (Nat.le_div_iff_mul_le (show 0<P.a from by exact (show 0<a by omega))).mpr
    calc
      _ = 29*a*(a*a) := by change 29*a^2*a=_; ring
      _ ≤ t*p := Nat.mul_le_mul ht hp
      _ ≤ P.H := Nat.le_succ _
  have pos : 0<a := by omega
  have nn : 0<P.n := (Nat.mul_pos (by decide : 0<841) (Nat.pow_pos pos)).trans_le count
  obtain ⟨c,_,yes⟩ := (verify_iff (A:=P.W) (B:=P.H) (n:=P.n) pos (Nat.succ_pos a) nn).mp fit
  refine ⟨fit,k,height,⟨c,yes⟩,?_⟩
  intro d valid
  have e := exact_length (unchanged ha).2 valid
  change d.length=2*(P.n+parameter P.W P.H P.a P.b P.n) at e
  rw [k] at e
  exact ⟨e,by omega⟩

#print axioms witness
#print axioms unchanged
#print axioms cost
end KernelReferee
