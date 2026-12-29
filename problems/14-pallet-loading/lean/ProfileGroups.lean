import ProfileHull
import ProfileTrim
import ProfileExact

/-! A profile of multiplicity c contributes two grids. Three kinds
give six grids. A bottom band and a partial last row use at most two
additional grids. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Progression

variable {W H a b P R m k l U X Y p r : ℕ}

theorem Three.group (p r c i j : ℕ) (slot : i*b+j*a≤H) :
    GridPlan a b (c*max (p*b) (r*a)) H 2 (c*p*j) (c*r*i) := by
  let M := max (p*b) (r*a)
  have h : GridPlan a b (c*M) (j*a) 1 (c*p*j) 0 := by
    apply (GridPlan.grid (a:=a) (b:=b) false (c*p) j).pad _ le_rfl
    change c*p*b≤c*M
    rw [mul_assoc]
    exact Nat.mul_le_mul_left c (le_max_left _ _)
  have v : GridPlan a b (c*M) (i*b) 1 0 (c*r*i) := by
    apply (GridPlan.grid (a:=a) (b:=b) true (c*r) i).pad _ le_rfl
    change c*r*a≤c*M
    rw [mul_assoc]
    exact Nat.mul_le_mul_left c (le_max_right _ _)
  rw [add_comm] at slot
  simpa only [add_zero,zero_add] using (h.above v).pad le_rfl slot

/-- Each strip is wide enough for p horizontal or r vertical tiles. -/
theorem Three.Mix.six (mix : Three.Mix H a b U P X Y 1)
    (h : P*p*b≤W) (v : P*r*a≤W) : GridPlan a b W H 6 (p*Y) (r*X) := by
  obtain ⟨A,B,C,c,d,e,va,vb,vc,sum,hx,hy⟩ := mix
  rw [mul_one] at sum
  rw [one_mul] at hx hy
  let M := max (p*b) (r*a)
  have wide : c*M+d*M+e*M≤W := by
    rw [← add_mul,← add_mul,sum]
    rcases le_total (p*b) (r*a) with le|le
    · unfold M
      rwa [max_eq_right le,← mul_assoc]
    · unfold M
      rwa [max_eq_left le,← mul_assoc]
  have first := Three.group p r c A.1 A.2 va.2
  have second := Three.group p r d B.1 B.2 vb.2
  have third := Three.group p r e C.1 C.2 vc.2
  have plan := ((first.beside second).beside third).pad wide le_rfl
  have hor : c*p*A.2+d*p*B.2+e*p*C.2=p*Y := by rw [← hy]; ring
  have ver : c*r*A.1+d*r*B.1+e*r*C.1=r*X := by rw [← hx]; ring
  rw [hor,ver] at plan
  exact plan

private theorem many (d : Triangle W a b P R m) (u v : Fin P → ℕ)
    (fit : ∀ i, u i*b+v i*a≤H) (tot : (∑ i, v i)=k) :
    GridPlan a b W H 6 k (m*∑ i, u i) := by
  have valid (i) : Three.Valid H a b H (u i,v i) :=
    ⟨(Nat.le_mul_of_pos_right _ d.hb).trans ((Nat.le_add_right _ _).trans (fit i)),fit i⟩
  have mix := Three.from_profiles d.ha d.hp u v valid
  have wide : P*m*a≤W := by
    rw [mul_comm P m]
    have le : m*P≤R := by have := d.rem; omega
    exact (Nat.mul_le_mul_right a le).trans d.y
  have g := mix.six (p:=1) (by simpa using d.x) wide
  rwa [one_mul,tot] at g

/-- The divisible case needs no common bottom band. -/
theorem Triangle.seven (d : Triangle W a b P R m) (div : R=m*P) :
    RealSplit W H a b k l ↔ ∃ c≤7, GridPlan a b W H c k l := by
  refine ⟨fun pack => ?_,fun ⟨_,_,g⟩ => g.sound⟩
  obtain ⟨q,z,_,_,u,v,fit,tot,room,_⟩ := d.necessary pack
  simp only [z div,zero_mul,tsub_zero,zero_add] at fit room
  exact (many d u v fit tot).trim_vertical room

/-- All splits on either of the two width classes have a
certificate with at most eight grids, regardless of height. -/
theorem Triangle.eight (d : Triangle W a b P R m) :
    RealSplit W H a b k l ↔ ∃ c≤8, GridPlan a b W H c k l := by
  refine ⟨fun pack => ?_,fun ⟨_,_,g⟩ => g.sound⟩
  obtain ⟨q,_,height,_,u,v,fit,tot,room,_⟩ := d.necessary pack
  have top := many d u v fit tot
  have bottom : GridPlan a b W (q*b) 1 0 (R*q) :=
    (GridPlan.grid (a:=a) (b:=b) true R q).pad d.y le_rfl
  have combined := bottom.above top
  rw [Nat.add_sub_of_le height,zero_add,mul_comm R q] at combined
  exact combined.trim_vertical room

#print axioms Three.Mix.six
#print axioms Triangle.seven
#print axioms Triangle.eight
end PalletLoading.Support.Sampling.Profile
