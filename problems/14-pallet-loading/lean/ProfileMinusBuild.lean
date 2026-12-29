import ProfileMinus

/-! Place the common bottom rows, then shorten one strip by a. Choose
a strip with the fewest horizontal rows, so that only its vertical rows
remain above the common bottom part. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l i j c : ℕ}

theorem OneLess.excess (d : OneLess W a b P R m) :
    b<m*a ∧ (P-1)*(m*a-b)<a := by
  have high : W<(R+1)*a := by
    apply lt_of_not_ge
    intro h
    have bad := d.fits 0 (R+1) (by simpa using h)
    rw [zero_mul,zero_add,add_mul,one_mul,mul_comm R P] at bad
    have := d.hp
    omega
  rw [d.rem,mul_comm m P,mul_assoc] at high
  have less : b<m*a := lt_of_not_ge fun h => (not_le.mpr high)
    ((Nat.mul_le_mul_left P h).trans d.x)
  have e : P-1+1=P := Nat.sub_add_cancel d.hp
  have bad : W<(P-1)*b+m*a := by
    apply lt_of_not_ge
    intro h
    have f := d.fits (P-1) m h
    have g := congrArg (fun z => z*R) e
    linarith only [f,g,d.rem]
  refine ⟨less,?_⟩
  rw [Nat.mul_sub]
  have g := congrArg (fun z => z*(m*a)) e
  have h := congrArg (fun z => z*a) d.rem
  have f : (P-1)*(m*a)<(P-1)*b+a := by linarith only [d.y,bad,g,h]
  have := d.ha
  omega

private theorem segment (room : i*b+j*a≤H) (wide : 0<j → b≤c*a) :
    GridPlan a b (c*a) H 2 j (c*i) := by
  have h : GridPlan a b (c*a) (j*a) 1 j 0 := by
    rcases eq_zero_or_pos j with e|pos
    · subst j
      have z : GridPlan a b 0 0 1 0 0 := by
        simpa [AxisChange.size] using GridPlan.grid (a:=a) (b:=b) false 0 0
      exact z.pad (Nat.zero_le _) (Nat.zero_le _)
    · have f : GridPlan a b (1*b) (j*a) 1 (1*j) 0 := GridPlan.grid false 1 j
      rw [one_mul,one_mul] at f
      exact f.pad (wide pos) le_rfl
  have v : GridPlan a b (c*a) (i*b) 1 0 (c*i) := GridPlan.grid true c i
  rw [add_comm] at room
  simpa only [add_zero,zero_add] using (h.above v).pad le_rfl room

private theorem combine (u v w : Fin P → ℕ) (room : ∀ i, u i*b+v i*a≤H)
    (wide : ∀ i, 0<v i → b≤w i*a) (S : Finset (Fin P)) :
    ∃ c, GridPlan a b ((∑ i ∈ S, w i)*a) H c (∑ i ∈ S, v i) (∑ i ∈ S, w i*u i) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : GridPlan a b 0 0 1 0 0 := by
      simpa [AxisChange.size] using GridPlan.grid (a:=a) (b:=b) false 0 0
    exact ⟨1,by simpa using h.pad le_rfl (Nat.zero_le H)⟩
  | @insert i S ne ih =>
    obtain ⟨c,p⟩ := ih
    rw [sum_insert ne,sum_insert ne,sum_insert ne,add_mul]
    exact ⟨_,(segment (room i) (wide i)).beside p⟩

theorem OneLess.realize (d : OneLess W a b P R m) (g : Reduced H a b P m k l) :
    RealSplit W H a b k l := by
  obtain ⟨u,v,fit,total,room⟩ := g
  obtain ⟨j,_,low⟩ := exists_min_image (univ : Finset (Fin P)) v
    ⟨⟨0,d.hp⟩,mem_univ _⟩
  let q := v j
  let h (i) := v i-q
  let w (i) := if i=j then m-1 else m
  have eq (i) : h i+q=v i := Nat.sub_add_cancel (low i (mem_univ _))
  have bottom : q*a≤H := (Nat.le_add_left _ _).trans (fit j)
  have top (i) : u i*b+h i*a≤H-q*a := by
    have t := fit i
    rw [← eq i,add_mul] at t
    omega
  have space (i) (hi : 0<h i) : b≤w i*a := by
    have ne : i≠j := by intro e; simp [h,e,q] at hi
    rw [show w i=m from if_neg ne]
    exact d.excess.1.le
  have width (i) : w i+(if i=j then 1 else 0)=m := by
    have := d.hm
    unfold w
    split <;> omega
  have span : (∑ i, w i)=R := by
    have e := sum_congr (s₁:=univ) rfl (fun i _ => width i)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_ite_eq'] at e
    rw [mul_comm P m,← d.rem,if_pos (mem_univ _)] at e
    omega
  have cost : l≤∑ i, w i*u i := by
    have e (i) : w i*u i+(if i=j then u j else 0)=m*u i := by
      rw [← width i,add_mul]
      by_cases ne : i=j <;> simp [ne]
    have s := sum_congr (s₁:=univ) rfl (fun i _ => e i)
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),← mul_sum] at s
    have := room j
    omega
  have remaining : P*q+(∑ i, h i)=k := by
    have e := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,total] at e
    omega
  obtain ⟨c,p⟩ := combine u h w top space univ
  rw [span] at p
  have layer : GridPlan a b W (q*a) 1 (P*q) 0 :=
    (GridPlan.grid (a:=a) (b:=b) false P q).pad d.x le_rfl
  have layout := layer.above (p.pad d.y le_rfl)
  rw [Nat.add_sub_of_le bottom,remaining,zero_add] at layout
  exact trim layout.sound cost

theorem OneLess.exact (d : OneLess W a b P R m) :
    RealSplit W H a b k l ↔ Reduced H a b P m k l :=
  ⟨d.necessary,d.realize⟩

#print axioms OneLess.excess
#print axioms OneLess.realize
#print axioms OneLess.exact
end PalletLoading.Support.Sampling.Profile
