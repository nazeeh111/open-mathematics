import StairTrace

/-! Keep the original horizontal coordinates, change the heights to
d and d+1, and apply a width profile bound to each occupied row.
A grid keeps its full dimensions in number of columns and rows. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Finset Lines Progression Fifteen

variable {n W H a b U d u v k l : ℕ} {G : Fin n → Block}

def band (a b d : ℕ) (z : Block) : Band :=
  ⟨liftAt b a (d+1) d z.y,z.cols,z.rows⟩

private theorem tall (ha : 0<a) (hb : 0<b) (d : ℕ) (z : Block) {Y : ℕ}
    (h : z.top a b≤Y) :
    (band a b d z).high (if z.turned then d+1 else d)≤liftAt b a (d+1) d Y := by
  cases e : z.turned
  · simpa [band,Band.high,e] using
      (extend (c:=d+1) (d:=d) (i:=0) (j:=z.rows) (x:=z.y) (y:=Y) hb ha
        (by simpa [Block.top,size,e] using h))
  · simpa [band,Band.high,e] using
      (extend (c:=d+1) (d:=d) (i:=z.rows) (j:=0) (x:=z.y) (y:=Y) hb ha
        (by simpa [Block.top,size,e] using h))

private theorem no_overlap (ha : 0<a) (hb : 0<b) (d : ℕ) (p : Layout W H a b k l G)
    (C D : Finset (Fin n)) (x : ∀ i ∈ C, (G i).turned=false)
    (y : ∀ i ∈ D, (G i).turned=true) (t : ℕ) :
    active C (band a b d ∘ G) d t*b+active D (band a b d ∘ G) (d+1) t*a≤W := by
  classical
  let B := band a b d ∘ G
  let rows (s) := fun i => (B i).low≤t ∧ t<(B i).high s
  let S := C.filter (rows d)
  let T := D.filter (rows (d+1))
  let A (i) := axis (G i).x ((G i).cols*size a b (G i).turned)
  have dis : Disjoint S T := by
    rw [disjoint_left]
    intro i f g
    exact Bool.false_ne_true ((x i (mem_filter.mp f).1).symm.trans (y i (mem_filter.mp g).1))
  have on (i) (h : i ∈ S ∪ T) : (B i).low≤t ∧
      t<(B i).high (if (G i).turned then d+1 else d) := by
    rcases mem_union.mp h with c|c
    · obtain ⟨h,s⟩ := mem_filter.mp c
      rw [x _ h]; exact s
    · obtain ⟨h,s⟩ := mem_filter.mp c
      rw [y _ h]; exact s
  have apart (i j) (hi : i ∈ S ∪ T) (hj : j ∈ S ∪ T) :
      ¬(G i).top a b≤(G j).y := by
    intro h
    exact (not_le.mpr (on i hi).2) ((tall ha hb d _ h).trans (on j hj).1)
  have clear : (↑(S ∪ T) : Set (Fin n)).PairwiseDisjoint A := by
    intro i hi j hj ne
    change Disjoint (A i) (A j)
    rw [disjoint_left]
    intro z h g
    simp only [A,axis_mem] at h g
    rcases p.apart i j ne with e|e|e|e
    · unfold Block.right at e; omega
    · unfold Block.right at e; omega
    · exact apart i j hi hj e
    · exact apart j i hj hi e
  have sub : (S ∪ T).biUnion A ⊆ axis 0 W := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    have e := (p.inside i).1
    unfold Block.right at e
    simp only [A,axis_mem] at h ⊢
    omega
  have hor (i) (hi : i ∈ S) : (A i).card=(G i).cols*b := by
    simp [A,x i (mem_filter.mp hi).1,size]
  have ver (i) (hi : i ∈ T) : (A i).card=(G i).cols*a := by
    simp [A,y i (mem_filter.mp hi).1,size]
  have bound := card_le_card sub
  rw [card_biUnion clear,axis_card,sum_union dis,sum_congr rfl hor,
    sum_congr rfl ver,← sum_mul,← sum_mul] at bound
  unfold active Band.load
  rw [← sum_filter,← sum_filter]
  exact bound

theorem trace (ha : 0<a) (hb : 0<b) (wx : FitsInto W b a U u v)
    (hy : FitsInto H b a (height d) (d+1) d) (p : Layout W H a b k l G) :
    ∃ (S T : Finset (Fin n)) (B : Fin n → Band), Trace U d u v k l S T B := by
  let C := univ.filter (fun i => (G i).turned=false)
  let D := univ.filter (fun i => (G i).turned=true)
  have x (i) (hi : i ∈ C) := (mem_filter.mp hi).2
  have y (i) (hi : i ∈ D) := (mem_filter.mp hi).2
  have up (i) := (tall ha hb d (G i) (p.inside i).2).trans (within hy le_rfl)
  refine ⟨C,D,band a b d ∘ G,?_,?_,?_,?_,?_,?_⟩
  · rw [disjoint_left]
    intro i f g
    exact Bool.false_ne_true ((x i f).symm.trans (y i g))
  · unfold C
    rw [sum_filter]
    exact p.h
  · unfold D
    rw [sum_filter]
    exact p.v
  · intro i hi
    simpa only [Function.comp_apply,x i hi,Bool.false_eq_true,if_false] using up i
  · intro i hi
    simpa only [Function.comp_apply,y i hi,if_true] using up i
  · intro t
    rw [mul_comm u,mul_comm v]
    exact wx _ _ (no_overlap ha hb d p C D x y t)

theorem trace_real (ha : 0<a) (hb : 0<b) (wx : FitsInto W b a U u v)
    (hy : FitsInto H b a (height d) (d+1) d) (p : RealSplit W H a b k l) :
    ∃ (S T : Finset (Fin (k+l))) (B : Fin (k+l) → Band), Trace U d u v k l S T B := by
  obtain ⟨o,hor,ver,x,y,inside,clear⟩ := real_split_iff.mp p
  let G (i : Fin (k+l)) : Block := ⟨x i,y i,o i,1,1⟩
  apply trace (G:=G) ha hb wx hy
  refine ⟨hor,ver,?_,?_⟩
  · intro i
    simpa [G,Block.right,Block.top] using inside i
  · intro i j ne
    simpa [G,Apart,Block.right,Block.top] using clear i j ne

#print axioms trace
#print axioms trace_real
end PalletLoading.Support.Sampling.Profile.Stairs
