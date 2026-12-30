import StairFive

/-! Every valid choice of staircase parameters has a five-record
certificate accepted by the reflected verifier. The proof compares
each run with the geometry of the original blueprint. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Stairs Stairs.Blueprint Fifteen AxisChange

variable {r s : Run} {a b : ℕ} {i j : ℤ} {A B : Block}

theorem Matches.clear (x : Matches r b i A) (y : Matches s b j B) (h : Apart a b A B) :
    ¬Overlap a b r s i j := by
  unfold Overlap
  rw [Run.right_val,Run.right_val,Run.top_val,Run.top_val]
  unfold Run.width Run.high
  rw [x.x,x.y,x.cols,x.turned,x.rows,y.x,y.y,y.cols,y.turned,y.rows]
  unfold Apart Block.right Block.top at h
  omega

variable {d g q e : ℕ}

private theorem shape (p : Parameters d g q e) (i : Fin 5) :
    let r := steps d g q e i
    0<r.times ∧ 0<r.rows ∧ (r.times=1 ∨ r.high (short d g) (long d g)≤long d g) := by
  have positive := p.toScale.hd
  have small := Blueprint.order p
  fin_cases i <;> simp [steps,Run.high,size,positive,small]

private theorem instance_at (p : Parameters d g q e) (fit : e≤q) (i : Fin 5)
    (j : ℤ) (h : ValidIndex (steps d g q e i) j) :
    ∃ z : Index d, source z=i ∧
      Matches (steps d g q e i) (long d g) j (boxes d g q e z) := by
  unfold ValidIndex Run.last at h
  have low : j.toNat<(steps d g q e i).times := by omega
  have value := decoded p fit i j.toNat low
  rwa [Int.toNat_of_nonneg h.1] at value

theorem step_good (p : Parameters d g q e) (fit : e≤q) (i : Fin 5) :
    (steps d g q e i).check (width d g) (board d g) (short d g) (long d g)=true := by
  have f := shape p i
  dsimp only at f
  have last : 0≤(steps d g q e i).last := by unfold Run.last; omega
  obtain ⟨z,_,x⟩ := instance_at p fit i 0 ⟨le_rfl,last⟩
  obtain ⟨w,_,y⟩ := instance_at p fit i _ ⟨last,le_rfl⟩
  rw [Run.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨f,x.bounds (inside p fit z)⟩,y.bounds (inside p fit w)⟩

theorem step_clear (p : Parameters d g q e) (fit : e≤q) (i j : Fin 5) (ne : i≠j) :
    collide (short d g) (long d g) (steps d g q e i) (steps d g q e j)=false := by
  have no : ¬Clash (short d g) (long d g) (steps d g q e i) (steps d g q e j) := by
    rintro ⟨u,v,x,y,h⟩
    obtain ⟨z,hz,first⟩ := instance_at p fit i _ x
    obtain ⟨w,hw,second⟩ := instance_at p fit j _ y
    have distinct : z≠w := fun eq => ne (hz.symm.trans ((congrArg source eq).trans hw))
    exact first.clear second (Blueprint.separate p z w distinct) h
  have iffC := collide_iff (Scale.hb d g) (step_good p fit i) (step_good p fit j)
  cases eq : collide (short d g) (long d g) (steps d g q e i) (steps d g q e j)
  · rfl
  · exact False.elim (no (iffC.mp eq))

theorem horizontal_count (p : Parameters d g q e) (fit : e≤q) :
    (∑ i, (steps d g q e i).twice false)=2*(horizontal d g q e:ℤ) := by
  have sub : ((q-e:ℕ):ℤ)=(q:ℤ)-e := Nat.cast_sub fit
  have step : ((d-1:ℕ):ℤ)=(d:ℤ)-1 := by
    rw [Nat.cast_sub (show 1≤d from p.toScale.hd),Nat.cast_one]
  simp [Fin.sum_univ_succ,steps,Run.twice,horizontal,sub,step]
  ring

theorem vertical_count (g : ℕ) (fit : e≤q) :
    (∑ i, (steps d g q e i).twice true)=2*(vertical d q e:ℤ) := by
  have sub : ((q-e:ℕ):ℤ)=(q:ℤ)-e := Nat.cast_sub fit
  simp [Fin.sum_univ_succ,steps,Run.twice,vertical,Stairs.peak,sub]
  ring

theorem accepted (p : Parameters d g q e) (fit : e≤q) :
    check (width d g) (board d g) (short d g) (long d g)
      (horizontal d g q e) (vertical d q e) (steps d g q e)=true := by
  rw [check,decide_eq_true_eq]
  exact ⟨Scale.ha _ _,Scale.hb _ _,step_good p fit,step_clear p fit,
    horizontal_count p fit,vertical_count _ fit⟩

#print axioms step_good
#print axioms step_clear
#print axioms horizontal_count
#print axioms vertical_count
#print axioms accepted
end PalletLoading.Support.Sampling.Profile.Runs
