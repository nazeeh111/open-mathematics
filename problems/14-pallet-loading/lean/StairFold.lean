import StairPackets

/-! When q equals e, the bottom grid starts the same arithmetic
progression as the other moving horizontal grids. Combining them
uses four records in total. -/

namespace PalletLoading.Support.Sampling.Profile.Runs.Four
open Stairs Stairs.Blueprint Fifteen AxisChange

variable {d g e : ℕ}

def four (d g e : ℕ) (i : Fin 4) : Run :=
  if i.val=0 then ⟨false,d+1,1,⟨0,(e*short d g:ℕ)⟩,0,⟨e,0⟩⟩
  else steps d g e e ⟨i.val+1,by omega⟩

theorem step_count (d g e : ℕ) :
    (∑ i, (four d g e i).times)=3*d+2 := by
  simp [Fin.sum_univ_succ,four,steps]
  omega

theorem decoded (p : Parameters d g e e) (i : Fin 4) (j : ℕ)
    (low : j<(four d g e i).times) :
    ∃ z : Index d, (source z).val-1=i.val ∧
      Matches (four d g e i) (long d g) j (boxes d g e e z) := by
  by_cases zero : i.val=0
  · have h : j<d+1 := by simpa only [four,if_pos zero] using low
    rw [four,if_pos zero]
    refine ⟨.inl ⟨j,h⟩,?_,rfl,rfl,?_,?_,?_,?_⟩
    · by_cases hj : j=0 <;> simp [source,zero,hj]
    · by_cases hj : j=0 <;> simp [boxes,row,edge,Form.eval,hj]
      ring
    · simp [boxes,row,Run.bottom,Form.eval]
    · simp [boxes,row,Form.eval]
    · simpa [boxes,row] using p.pos
  · rw [four,if_neg zero] at low ⊢
    obtain ⟨z,eq,hit⟩ := Runs.decoded p le_rfl _ j low
    exact ⟨z,by rw [eq]; simp,hit⟩

private theorem shape (p : Parameters d g e e) (i : Fin 4) :
    let r := four d g e i
    0<r.times ∧ 0<r.rows ∧ (r.times=1 ∨ r.high (short d g) (long d g)≤long d g) := by
  have positive := p.toScale.hd
  have small := Blueprint.order p
  fin_cases i <;> simp [four,steps,Run.high,size,positive,small]

private theorem instance_at (p : Parameters d g e e) (i : Fin 4)
    (j : ℤ) (h : ValidIndex (four d g e i) j) :
    ∃ z : Index d, (source z).val-1=i.val ∧
      Matches (four d g e i) (long d g) j (boxes d g e e z) := by
  unfold ValidIndex Run.last at h
  have low : j.toNat<(four d g e i).times := by omega
  have value := decoded p i j.toNat low
  rwa [Int.toNat_of_nonneg h.1] at value

theorem step_good (p : Parameters d g e e) (i : Fin 4) :
    (four d g e i).check (width d g) (board d g) (short d g) (long d g)=true := by
  have f := shape p i
  dsimp only at f
  have last : 0≤(four d g e i).last := by unfold Run.last; omega
  obtain ⟨z,_,x⟩ := instance_at p i 0 ⟨le_rfl,last⟩
  obtain ⟨w,_,y⟩ := instance_at p i _ ⟨last,le_rfl⟩
  rw [Run.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨f,x.bounds (inside p le_rfl z)⟩,y.bounds (inside p le_rfl w)⟩

theorem step_clear (p : Parameters d g e e) (i j : Fin 4) (ne : i≠j) :
    collide (short d g) (long d g) (four d g e i) (four d g e j)=false := by
  have no : ¬Clash (short d g) (long d g) (four d g e i) (four d g e j) := by
    rintro ⟨u,v,x,y,h⟩
    obtain ⟨z,hz,first⟩ := instance_at p i _ x
    obtain ⟨w,hw,second⟩ := instance_at p j _ y
    have distinct : z≠w := fun eq => ne (Fin.ext (by subst w; omega))
    exact first.clear second (Blueprint.separate p z w distinct) h
  have iffC := collide_iff (Scale.hb d g) (step_good p i) (step_good p j)
  cases eq : collide (short d g) (long d g) (four d g e i) (four d g e j)
  · rfl
  · exact False.elim (no (iffC.mp eq))

theorem horizontal_count (p : Parameters d g e e) :
    (∑ i, (four d g e i).twice false)=2*(horizontal d g e e:ℤ) := by
  have step : ((d-1:ℕ):ℤ)=(d:ℤ)-1 := by
    rw [Nat.cast_sub (show 1≤d from p.toScale.hd),Nat.cast_one]
  simp [Fin.sum_univ_succ,four,steps,Run.twice,horizontal,step]
  ring

theorem vertical_count (g : ℕ) :
    (∑ i, (four d g e i).twice true)=2*(vertical d e e:ℤ) := by
  simp [Fin.sum_univ_succ,four,steps,Run.twice,vertical,Stairs.peak]
  ring

theorem accepted (p : Parameters d g e e) :
    check (width d g) (board d g) (short d g) (long d g)
      (horizontal d g e e) (vertical d e e) (four d g e)=true := by
  rw [check,decide_eq_true_eq]
  exact ⟨Scale.ha _ _,Scale.hb _ _,step_good p,step_clear p,
    horizontal_count p,vertical_count _⟩


theorem canonical (p : Parameters d g e e) (i : Fin 4) : (four d g e i).Canonical := by
  have ne : d≠1 := by have := p.large; omega
  have pos : d≠0 := by have := p.large; omega
  fin_cases i <;> simp [Run.Canonical,four,steps,ne,pos]

theorem bounded (p : Parameters d g e e) (i : Fin 4) :
    Run.Bounded (width d g) (board d g) (four d g e i) :=
  Run.size_bound (Scale.ha _ _) (Scale.hb _ _) (step_good p i) (canonical p i)

#print axioms step_count
#print axioms decoded
#print axioms accepted
#print axioms bounded
end PalletLoading.Support.Sampling.Profile.Runs.Four
