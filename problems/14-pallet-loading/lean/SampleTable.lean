import SupportChecker
import LineBalance

/-!
Joint sampling at all nonnegative rational scales.

Write z/m for the length on the horizontal axis that replaces v,
with u replaced by 1. The numerators, denominators, and residue
offsets on the two axes are independent. The same two integer
tables bound the incidences at every one of these scales.
-/

namespace PalletLoading.Support.Sampling
open AxisChange Finset Lines

variable {n W H u v m z p q k l : ℕ} {o : Fin n → Bool} {x y : Fin n → ℕ}

/-- Linear interpolation, multiplied by m, at wall length L/m. -/
def interpolate (C : ℕ → ℕ) (m L : ℕ) :=
  (m-L%m)*C (L/m) + L%m*C (L/m+1)

/-- The numerator is z, the denominator m, and r is the sampled residue. -/
structure Sample where
  m : ℕ
  z : ℕ
  r : ℕ

namespace Sample
variable (s : Sample)

/-- Every residue of an integer wall samples either its floor or its
ceiling number of columns after division by the denominator. -/
def cols (W u v : ℕ) := res s.m s.r (axis 0 (wall W u v s.m s.z))

/-- t specifies the label of the tiles whose length becomes z/m. -/
def part (u v : ℕ) (t b : Bool) (x : ℕ) :=
  res s.m s.r (axis (liftAt u v s.m s.z x) (if b=t then s.z else s.m))

def hits (u v : ℕ) (t : Bool) (o : Fin n → Bool) (x : Fin n → ℕ) :=
  ∑ i, if o i=t then (s.part u v t (o i) (x i)).card else 0

private theorem shifted (hu : 0<u) (hv : 0<v) {t b : Bool} {a c : ℕ}
    (h : a + (if b=t then v else u) ≤ c) :
    liftAt u v s.m s.z a + (if b=t then s.z else s.m) ≤ liftAt u v s.m s.z c := by
  by_cases e : b=t
  · rw [if_pos e] at h ⊢
    simpa using step (c:=s.m) (d:=s.z) hu hv false (by simpa [size] using h :
      a + size u v false ≤ c)
  · rw [if_neg e] at h ⊢
    simpa using step (c:=s.m) (d:=s.z) hu hv true (by simpa [size] using h :
      a + size u v true ≤ c)

private theorem contained (hu : 0<u) (hv : 0<v) {t b : Bool} {a : ℕ}
    (h : a + (if b=t then v else u) ≤ W) :
    s.part u v t b a ⊆ s.cols W u v := by
  have g := s.shifted hu hv h
  rw [← wall_eq (W:=W) hu hv] at g
  intro c hc
  simp only [part,cols,res,mem_filter,axis_mem] at hc ⊢
  omega

private theorem count_le (hu : 0<u) (hv : 0<v) {t : Bool}
    (fit : ∀ i, x i + (if o i=t then v else u) ≤ W)
    (bound : (s.cols W u v).card≤p) :
    s.hits u v t o x ≤ n*p := by
  calc
    _ ≤ ∑ _i : Fin n, p := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact (card_le_card (s.contained hu hv (fit i))).trans bound
      · exact Nat.zero_le _
    _ = n*p := by simp

/-- On a unit interval every residue is met exactly once. Consequently
the sum of two independent incidence counts counts distinct crossings. -/
theorem crossing (d : Sample) (hu : 0<u) (hv : 0<v)
    (hs : s.r<s.m) (hd : d.r<d.m)
    (fx : ∀ i, x i + (if o i=false then v else u) ≤ W)
    (fy : ∀ i, y i + (if o i=true then v else u) ≤ H)
    (sep : ∀ i j, i≠j →
      x i + (if o i=false then v else u) ≤ x j ∨
      x j + (if o j=false then v else u) ≤ x i ∨
      y i + (if o i=true then v else u) ≤ y j ∨
      y j + (if o j=true then v else u) ≤ y i) :
    s.hits u v false o x + d.hits u v true o y ≤
      (s.cols W u v).card * (d.cols H u v).card := by
  let cells (i : Fin n) :=
    s.part u v false (o i) (x i) ×ˢ d.part u v true (o i) (y i)
  have sub : univ.biUnion cells ⊆ s.cols W u v ×ˢ d.cols H u v := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_product.mpr ⟨s.contained hu hv (fx i) a,d.contained hu hv (fy i) b⟩
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint cells := by
    intro i _ j _ ij
    change Disjoint (cells i) (cells j)
    rw [disjoint_left]
    intro z zi zj
    have e := (sep i j ij).imp (s.shifted hu hv) (Or.imp (s.shifted hu hv)
      (Or.imp (d.shifted hu hv) (d.shifted hu hv)))
    simp only [cells,mem_product,part,res,mem_filter,axis_mem] at zi zj
    omega
  have c := card_le_card sub
  rw [card_biUnion dis,card_product] at c
  apply le_trans _ c
  unfold hits
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  cases e : o i <;> simp [cells,part,e,one_hit _ _ _ hs,one_hit _ _ _ hd]

end Sample

/-- We maximize over samples of size *at most* p, so that the table is
monotone, even without proving that each sample size is attained. -/
private def attainable (W u v : ℕ) (t : Bool) (o : Fin n → Bool) (x : Fin n → ℕ)
    (p c : ℕ) : Prop :=
  ∃ s : Sample, s.r<s.m ∧ (s.cols W u v).card ≤ p ∧ s.hits u v t o x=c

noncomputable def peak (W u v : ℕ) (t : Bool) (o : Fin n → Bool) (x : Fin n → ℕ)
    (p : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (attainable W u v t o x p) (n*p)

private theorem pick {t : Bool} (hu : 0<u) (hv : 0<v) (hp : W/u≤p)
    (fit : ∀ i, x i + (if o i=t then v else u) ≤ W) :
    attainable W u v t o x p (peak W u v t o x p) := by
  classical
  let s : Sample := ⟨1,0,0⟩
  have base : wall W u v 1 0 ≤ W/u := by
    apply (wall_le_iff hu hv).mpr
    intro i j ij
    rw [mul_zero,mul_one,add_zero,Nat.le_div_iff_mul_le hu]
    omega
  have size : (s.cols W u v).card≤p := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [axis_card]
    exact base.trans hp
  exact Nat.findGreatest_spec (s.count_le hu hv fit size) ⟨s,by decide,size,rfl⟩

private theorem below_peak {t : Bool} (hu : 0<u) (hv : 0<v)
    (fit : ∀ i, x i + (if o i=t then v else u) ≤ W)
    (s : Sample) (good : s.r<s.m) (sz : (s.cols W u v).card ≤ p) :
    s.hits u v t o x ≤ peak W u v t o x p := by
  classical
  exact Nat.le_findGreatest (s.count_le hu hv fit sz) ⟨s,good,sz,rfl⟩

theorem peak_mono {t : Bool} (hu : 0<u) (hv : 0<v)
    (fit : ∀ i, x i + (if o i=t then v else u) ≤ W)
    (hp : W/u≤p) (le : p≤q) : peak W u v t o x p ≤ peak W u v t o x q := by
  obtain ⟨s,hs,sc,sh⟩ := pick hu hv hp fit
  rw [← sh]
  exact below_peak hu hv fit s hs (sc.trans le)

private theorem all_offsets (hm : 0<m) (S : Finset ℕ) :
    ∑ r ∈ range m, (res m r S).card = S.card := by
  calc
    _ = ∑ r ∈ range m, ∑ _ ∈ res m r S, (1:ℕ) := by simp
    _ = S.card := by
      unfold res
      simp_rw [sum_filter]
      rw [sum_comm]
      simp [sum_ite_eq,Nat.mod_lt _ hm]

private theorem demand (hm : 0<m) (z u v : ℕ) (t : Bool)
    (o : Fin n → Bool) (x : Fin n → ℕ) :
    ∑ r ∈ range m, (Sample.mk m z r).hits u v t o x = count o t * z := by
  unfold Sample.hits count
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : o i=t
  · simp only [if_pos e,Sample.part,all_offsets hm,axis_card,one_mul]
  · simp [e]

/-- Each of the two possible sample sizes contributes its share to
the linear interpolation bound. -/
theorem supply_at {t : Bool} (hu : 0<u) (hv : 0<v)
    (fit : ∀ i, x i + (if o i=t then v else u) ≤ W)
    (m z L : ℕ) (hm : 0<m) (bound : wall W u v m z ≤ L) :
    count o t * z ≤ interpolate (peak W u v t o x) m L := by
  have lift (r : ℕ) : ((Sample.mk m z r).cols W u v).card ≤
      (res m r (axis 0 L)).card := by
    apply card_le_card
    intro c hc
    simp only [Sample.cols,res,mem_filter,axis_mem] at hc ⊢
    omega
  have rem := Nat.mod_lt L hm
  have group : range m = axis (L%m) (m-L%m) ∪ range (L%m) := by
    ext r
    simp only [mem_range,mem_union,axis_mem]
    omega
  have dis : Disjoint (axis (L%m) (m-L%m)) (range (L%m)) := by
    rw [disjoint_left]
    exact fun _ a b => (not_lt.mpr (axis_mem.mp a).1) (mem_range.mp b)
  rw [← demand hm z u v t o x,group,sum_union dis]
  apply Nat.add_le_add
  · have h : ∑ r ∈ axis (L%m) (m-L%m), (Sample.mk m z r).hits u v t o x ≤
        ∑ _ ∈ axis (L%m) (m-L%m), peak W u v t o x (L/m) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨lo,hi⟩ := axis_mem.mp hr
      have lt : r<m := by omega
      apply below_peak hu hv fit _ lt
      have c := residue_count lt L
      rw [if_neg (not_lt.mpr lo)] at c
      apply (lift r).trans
      omega
    rw [sum_const,smul_eq_mul,axis_card] at h
    exact h
  · have h : ∑ r ∈ range (L%m), (Sample.mk m z r).hits u v t o x ≤
        ∑ _ ∈ range (L%m), peak W u v t o x (L/m+1) := by
      refine sum_le_sum fun r hr => ?_
      have high := mem_range.mp hr
      have lt := high.trans rem
      apply below_peak hu hv fit _ lt
      have c := residue_count lt L
      rw [if_pos high] at c
      apply (lift r).trans
      omega
    rw [sum_const,smul_eq_mul,card_range] at h
    exact h

theorem supply {t : Bool} (hu : 0<u) (hv : 0<v)
    (fit : ∀ i, x i + (if o i=t then v else u) ≤ W)
    (m z : ℕ) (hm : 0<m) :
    count o t * z ≤ interpolate (peak W u v t o x) m (wall W u v m z) :=
  supply_at hu hv fit m z _ hm le_rfl

/-- A single table pair works simultaneously at all nonnegative rational
ratios. Their denominators on the two axes need not agree. -/
def Table (W H u v k l : ℕ) : Prop :=
  ∃ C D : ℕ → ℕ,
    (∀ p q : ℕ, W/u≤p → H/u≤q → C p+D q≤p*q) ∧
    (∀ m z : ℕ, 0<m → k*z≤interpolate C m (wall W u v m z)) ∧
    ∀ m z : ℕ, 0<m → l*z≤interpolate D m (wall H u v m z)

theorem table_of_oriented (hu : 0<u) (hv : 0<v) (h : Oriented W H u v v u o) :
    Table W H u v (count o false) (count o true) := by
  obtain ⟨x,y,fit,sep⟩ := h
  have f (b : Bool) : size u v b = (if b=false then v else u) := by cases b <;> rfl
  simp only [f] at fit sep
  simp only [size] at fit sep
  have fx (i) := (fit i).1
  have fy (i) := (fit i).2
  refine ⟨_,_,?_,supply hu hv fx,supply hu hv fy⟩
  intro p q hp hq
  obtain ⟨s,hs,sc,sh⟩ := pick hu hv hp fx
  obtain ⟨d,hd,dc,dh⟩ := pick hu hv hq fy
  rw [← sh,← dh]
  exact (s.crossing d hu hv hs hd fx fy sep).trans (Nat.mul_le_mul sc dc)

/-- Both choices of unit work for the original orientation counts. -/
theorem tables (hu : 0<u) (hv : 0<v) (pack : RealPacks W H u v n) :
    ∃ k l, k+l=n ∧ Compatible W H u v k l ∧
      Table W H u v k l ∧ Table W H v u l k := by
  obtain ⟨o,p,c⟩ := compatible hu hv pack
  let q := fun i => !(o i)
  have turn : Oriented W H v u u v q := by
    obtain ⟨x,y,f,s⟩ := p
    have r (a b : ℕ) (i) : size a b (q i) = size b a (o i) := by
      unfold q
      cases o i <;> rfl
    refine ⟨x,y,?_,?_⟩
    · simp only [r]
      exact f
    · simp only [r]
      exact s
  have e (b : Bool) : count q b = count o (!b) := by
    unfold count
    refine sum_congr rfl fun i _ => ?_
    unfold q
    cases b <;> cases o i <;> rfl
  refine ⟨_,_,split o,c,table_of_oriented hu hv p,?_⟩
  simpa only [e,Bool.not_false,Bool.not_true] using table_of_oriented hv hu turn

#print axioms Sample.crossing
#print axioms peak_mono
#print axioms supply_at
#print axioms supply
#print axioms table_of_oriented
#print axioms tables
end PalletLoading.Support.Sampling
