import SampleLayers

/-! Project a real packing onto the height axis. At any level, if
h horizontal and v vertical tiles are present, their widths fit the
old wall. A triangular width profile gives Rh+Pv≤PR. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset AxisChange Lines Progression

variable {ι : Type} {a b W H P R k l z : ℕ} {C D : Finset ι} {y : ι → ℕ}

/-- The intervals of length d meeting the integer level t. -/
def live (S : Finset ι) (y : ι → ℕ) (d t : ℕ) :=
  S.filter (fun i => y i≤t ∧ t<y i+d)

theorem live_sub (S : Finset ι) (y : ι → ℕ) (d t : ℕ) : live S y d t ⊆ S :=
  filter_subset _ _

structure Timeline (a b P R H : ℕ) (C D : Finset ι) (y : ι → ℕ) : Prop where
  dis : Disjoint C D
  hor : ∀ i ∈ C, y i+a≤H
  ver : ∀ i ∈ D, y i+b≤H
  bound : ∀ t, (live C y a t).card*R+(live D y b t).card*P≤P*R

theorem projection (p : RealSplit W H a b k l) (tri : FitsInto W b a (P*R) R P) :
    ∃ (C D : Finset (Fin (k+l))) (y : Fin (k+l) → ℕ),
      C.card=k ∧ D.card=l ∧ Timeline a b P R H C D y := by
  obtain ⟨o,ck,cl,x,y,fit,sep⟩ := real_split_iff.mp p
  let C := univ.filter (fun i => o i=false)
  let D := univ.filter (fun i => o i=true)
  have dis : Disjoint C D := by
    rw [disjoint_left]
    intro i h g
    exact Bool.false_ne_true ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
  have card (z) : (univ.filter (fun i => o i=z)).card=count o z := by
    unfold count
    rw [← sum_filter]
    simp
  refine ⟨C,D,y,(card _).trans ck,(card _).trans cl,dis,?_,?_,?_⟩
  · intro i hi
    simpa [size,(mem_filter.mp hi).2] using (fit i).2
  · intro i hi
    simpa [size,(mem_filter.mp hi).2] using (fit i).2
  intro t
  apply tri
  let U := live C y a t ∪ live D y b t
  let row (i : Fin (k+l)) := axis (x i) (size a b (o i))
  have sub : U.biUnion row ⊆ axis 0 W := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    have := (fit i).1
    simp only [row,axis_mem] at h ⊢
    omega
  have active (i) (hi : i ∈ U) : y i≤t ∧ t<y i+size b a (o i) := by
    rcases mem_union.mp hi with g|g
    · obtain ⟨c,lo,up⟩ := mem_filter.mp g
      simpa [size,(mem_filter.mp c).2] using And.intro lo up
    · obtain ⟨c,lo,up⟩ := mem_filter.mp g
      simpa [size,(mem_filter.mp c).2] using And.intro lo up
  have clear : (↑U : Set (Fin (k+l))).PairwiseDisjoint row := by
    intro i hi j hj ij
    change Disjoint (row i) (row j)
    rw [disjoint_left]
    intro z zi zj
    have f := active i hi
    have g := active j hj
    have h := sep i j ij
    simp only [row,axis_mem] at zi zj
    omega
  have hor (i) (hi : i ∈ live C y a t) : (row i).card=b := by
    simp [row,size,(mem_filter.mp (mem_filter.mp hi).1).2]
  have ver (i) (hi : i ∈ live D y b t) : (row i).card=a := by
    simp [row,size,(mem_filter.mp (mem_filter.mp hi).1).2]
  have h := card_le_card sub
  rw [card_biUnion clear,axis_card] at h
  unfold U at h
  rw [sum_union (dis.mono (live_sub _ _ _ _) (live_sub _ _ _ _)),
    sum_congr rfl hor,sum_congr rfl ver,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  exact h

theorem Timeline.vertical_cap (f : Timeline a b P R H C D y) (hp : 0<P) (z : ℕ) :
    (live D y b z).card ≤ R := by
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_comm R P]
  have := f.bound z
  omega

/-- When an entire vertical layer is present, it leaves no room for a
horizontal interval. -/
theorem Timeline.saturated (f : Timeline a b P R H C D y) (hr : 0<R)
    (eq : (live D y b z).card=R) : live C y a z=∅ := by
  have b := f.bound z
  rw [eq,mul_comm R P] at b
  apply card_eq_zero.mp
  exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right
    (show (live C y a z).card*R≤0*R by rw [zero_mul]; omega) hr)

#print axioms projection
#print axioms Timeline.vertical_cap
#print axioms Timeline.saturated
end PalletLoading.Support.Sampling.Profile
