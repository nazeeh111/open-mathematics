import ProfileTimeline

/-! Row and column counts for the same integer realization. A list
of sampled levels certifies an incidence bound when every possible
interval meets sufficiently many entries. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open AxisChange Finset Lines Progression

variable {ι : Type} {W H a b k l d : ℕ} {S C D : Finset ι} {x y : ι → ℕ}

private theorem line (o : ι → Bool) (dis : Disjoint C D)
    (h : ∀ i ∈ C, o i=false) (v : ∀ i ∈ D, o i=true)
    (fit : ∀ i, x i+size a b (o i)≤W)
    (sep : ∀ i j, i≠j →
      x i+size a b (o i)≤x j ∨ x j+size a b (o j)≤x i ∨
      y i+size b a (o i)≤y j ∨ y j+size b a (o j)≤y i) (t : ℕ) :
    (live C y a t).card*b+(live D y b t).card*a≤W := by
  classical
  let U := live C y a t ∪ live D y b t
  let row (i) := axis (x i) (size a b (o i))
  have sub : U.biUnion row ⊆ axis 0 W := by
    intro z hz
    obtain ⟨i,_,e⟩ := mem_biUnion.mp hz
    have := fit i
    simp only [row,axis_mem] at e ⊢
    omega
  have active (i) (hi : i ∈ U) : y i≤t ∧ t<y i+size b a (o i) := by
    rcases mem_union.mp hi with g|g
    · obtain ⟨c,lo,up⟩ := mem_filter.mp g
      simpa [size,h i c] using And.intro lo up
    · obtain ⟨c,lo,up⟩ := mem_filter.mp g
      simpa [size,v i c] using And.intro lo up
  have clear : (↑U : Set ι).PairwiseDisjoint row := by
    intro i hi j hj ij
    change Disjoint (row i) (row j)
    rw [disjoint_left]
    intro z zi zj
    have f := active i hi
    have g := active j hj
    have e := sep i j ij
    simp only [row,axis_mem] at zi zj
    omega
  have hor (i) (hi : i ∈ live C y a t) : (row i).card=b := by
    simp [row,size,h i (mem_filter.mp hi).1]
  have ver (i) (hi : i ∈ live D y b t) : (row i).card=a := by
    simp [row,size,v i (mem_filter.mp hi).1]
  have bound := card_le_card sub
  rw [card_biUnion clear,axis_card] at bound
  unfold U at bound
  rw [sum_union (dis.mono (live_sub _ _ _ _) (live_sub _ _ _ _)),
    sum_congr rfl hor,sum_congr rfl ver,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bound
  exact bound

/-- Both counts are propagated through a common set of coordinates. -/
structure Bands (W k l : ℕ) (C D : Finset ι) (x y : ι → ℕ) : Prop where
  first : C.card=k
  second : D.card=l
  hc : ∀ i ∈ C, x i+5≤W
  vc : ∀ i ∈ D, x i+3≤W
  hr : ∀ i ∈ C, y i+3≤13
  vr : ∀ i ∈ D, y i+5≤13
  rows : ∀ t, (live C y 3 t).card*5+(live D y 5 t).card*3≤W
  cols : ∀ z, (live C x 5 z).card*3+(live D x 3 z).card*5≤13
  distinct : ∀ t, (live D y 5 t).card=l → ∀ z, (live D x 3 z).card≤1

theorem bands (p : RealSplit W 13 3 5 k l) :
    ∃ (C D : Finset (Fin (k+l))) (x y : Fin (k+l) → ℕ), Bands W k l C D x y := by
  obtain ⟨o,ck,cl,x,y,fit,sep⟩ := real_split_iff.mp p
  let C := univ.filter (fun i => o i=false)
  let D := univ.filter (fun i => o i=true)
  have h (i) (hi : i ∈ C) := (mem_filter.mp hi).2
  have v (i) (hi : i ∈ D) := (mem_filter.mp hi).2
  have dis : Disjoint C D := by
    rw [disjoint_left]
    intro i hi he
    exact Bool.false_ne_true ((h i hi).symm.trans (v i he))
  have card (z) : (univ.filter (fun i => o i=z)).card=count o z := by
    unfold count
    rw [← sum_filter]
    simp
  refine ⟨C,D,x,y,(card _).trans ck,(card _).trans cl,?_,?_,?_,?_,
    line o dis h v (fun i => (fit i).1) sep,?_,?_⟩
  · intro i hi
    simpa [size,h i hi] using (fit i).1
  · intro i hi
    simpa [size,v i hi] using (fit i).1
  · intro i hi
    simpa [size,h i hi] using (fit i).2
  · intro i hi
    simpa [size,v i hi] using (fit i).2
  · apply line o dis h v (fun i => (fit i).2)
    intro i j ne
    have := sep i j ne
    tauto
  · intro t total z
    have eq : live D y 5 t=D :=
      eq_of_subset_of_card_le (live_sub _ _ _ _) ((card true).trans cl |>.trans total.symm).le
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,xi⟩ := mem_filter.mp hi
    obtain ⟨mj,xj⟩ := mem_filter.mp hj
    have yi := (mem_filter.mp (show i ∈ live D y 5 t by rwa [eq])).2
    have yj := (mem_filter.mp (show j ∈ live D y 5 t by rwa [eq])).2
    apply Classical.byContradiction
    intro ne
    have cut := sep i j ne
    simp [size,v i mi,v j mj] at cut
    omega

def hit (z d t : ℕ) := if z≤t ∧ t<z+d then 1 else 0

private theorem transpose (S : Finset ι) (y : ι → ℕ) (d : ℕ) (rows : List ℕ) :
    (rows.map (fun t => (live S y d t).card)).sum =
      ∑ i ∈ S, (rows.map (hit (y i) d)).sum := by
  induction rows with
  | nil => simp
  | cons t rows ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]
    have e : (∑ i ∈ S, hit (y i) d t)=(live S y d t).card := by
      unfold hit live
      rw [← sum_filter]
      simp
    rw [e]

theorem cover (fit : ∀ i ∈ S, y i+d≤13) (rows : List ℕ) (n : ℕ)
    (test : ∀ z : Fin (14-d), n≤(rows.map (hit z.val d)).sum) :
    n*S.card≤(rows.map (fun t => (live S y d t).card)).sum := by
  have nsum : n*S.card=∑ _i ∈ S, n := by simp [mul_comm]
  rw [transpose,nsum]
  exact sum_le_sum fun i h => test ⟨y i,by have := fit i h; omega⟩

theorem mass (fit : ∀ i ∈ S, x i+d≤W) :
    ∑ z ∈ range W, (live S x d z).card = S.card*d := by
  have count (i) (hi : i ∈ S) :
      (∑ z ∈ range W, if x i≤z ∧ z<x i+d then (1:ℕ) else 0)=d := by
    rw [← sum_filter]
    have range_eq : (range W).filter (fun z => x i≤z ∧ z<x i+d)=axis (x i) d := by
      ext z
      simp only [mem_filter,mem_range,axis_mem]
      have := fit i hi
      omega
    rw [range_eq]
    simp
  have e (z) : (live S x d z).card=∑ i ∈ S, if x i≤z ∧ z<x i+d then (1:ℕ) else 0 := by
    unfold live
    rw [← sum_filter]
    simp
  simp_rw [e]
  rw [sum_comm,sum_congr rfl count,sum_const,smul_eq_mul]

#print axioms bands
#print axioms cover
#print axioms mass
end PalletLoading.Support.Sampling.Profile.Fifteen
