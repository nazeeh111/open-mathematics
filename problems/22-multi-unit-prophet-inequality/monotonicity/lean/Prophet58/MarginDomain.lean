import Prophet58.MarginCounter
import Prophet58.MarginDimensions

/-! Restrict a hypothetical failure to a finite set described by a
single interval of selections for each number of rejections. -/
namespace Prophet58.Margin
noncomputable section

variable {k n m : ℕ}
set_option maxHeartbeats 900000

theorem last_iff (hm : 13 ≤ m) :
    k ≤ last m ↔ k < 44*m ∧ (k < 8*m ∨ (m<57 ∧ k < 8*m+640)) ∧
      k*m < 2500*(k+m) := by
  have e : k ≤ edge m ↔ k < 44*m ∧ (k < 8*m ∨ (m<57 ∧ k < 8*m+640)) := by
    unfold edge
    split <;> omega
  unfold last
  split
  next h =>
    have t := Nat.mul_le_mul_left k h
    rw [e]
    constructor
    · intro a
      exact ⟨a.1,a.2,by nlinarith only [t,hm]⟩
    · exact fun a => ⟨a.1,a.2.1⟩
  next h =>
    rw [le_min_iff,e,Nat.le_div_iff_mul_le (by omega : 0 < m-2500),
        Nat.mul_sub,show k*2500=2500*k by omega]
    omega

theorem short_domain (h : rangeTest k m) : k ≤ 22495 ∧ k+m ≤ 127550 := by
  obtain ⟨l,u,_,c⟩ := h
  obtain ⟨_,a,d⟩ := (last_iff l).mp c
  have f : k ≤ 22495 := by
    by_contra! e
    have r : 2813 ≤ m := by omega
    nlinarith only [e,r,d]
  refine ⟨f,?_⟩
  by_contra! b
  have g : 2552 ≤ k := by omega
  have j : 2552 ≤ m := by omega
  nlinarith only [g,j,b,d]

theorem wide_rejections (hk : 5 ≤ k) (hu : k ≤ 4449) (hm : 125000 ≤ n+1-k)
    (ht : k ≤ n) : IID.ratioInf k (n+1) < IID.ratioInf k n := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=i+j+2 := ⟨n-i-2,by omega⟩
  obtain ⟨C⟩ := calibration i j
  obtain ⟨b,r,l,u⟩ := Channel.checked (i+1) hk hu
  have p := Channel.table_margin Moment.Jet.checked r l u (by unfold Channel.size;omega) C
  rw [IID.original (by omega : i+1 ≤ i+j+2+1),IID.original ht]
  exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 2)
    (requested_pos (by omega : 1 ≤ i+1) ht)).trans (Channel.transfer C p))

theorem restrict_domain (hk : 1 ≤ k) (ht : k ≤ n)
    (e : ¬ IID.ratioInf k (n+1) < IID.ratioInf k n) :
    rangeTest k (n+1-k) := by
  have f : Channel.remains k n := by
    by_contra h
    exact e (IID.outside_finite hk ht h)
  have u : ¬ Reach.outer k n := by
    intro h
    exact e (sub_pos.mp (lt_trans (mul_pos (by norm_num : (0:ℝ) < 5/2) (requested_pos hk ht))
      (Reach.scaled hk ht h)))
  obtain ⟨a,_,_,l,t,d⟩ := f
  unfold Reach.outer at u
  have c : k*(n+1-k) < 2500*(k+(n+1-k)) := by
    rw [show k+(n+1-k)=n+1 by omega]
    exact t
  refine ⟨l,?_,a,(last_iff l).mpr ⟨by omega,d,c⟩⟩
  by_contra! m
  apply e
  apply wide_rejections a _ m ht
  by_contra! z
  nlinarith only [m,z,c]

end
end Prophet58.Margin
