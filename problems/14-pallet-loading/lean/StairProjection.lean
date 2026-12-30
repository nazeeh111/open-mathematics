import StairFold
import StairFew

/-! A trace that remembers the record and occurrence of every
grid. We use the full dependent index type of the certificate so
the orientation counts can be recovered separately. -/

namespace PalletLoading.Support.Sampling.Profile.Runs.Projection
open Stairs AxisChange Finset Fifteen
open Lines (axis axis_mem axis_card)

variable {ι : Type} [Fintype ι] {W H a b U d u v k l : ℕ} {G : ι → Block}

structure Arrangement (W H a b k l : ℕ) (G : ι → Block) : Prop where
  h : (∑ i, (G i).count false)=k
  v : (∑ i, (G i).count true)=l
  inside : ∀ i, (G i).right a b≤W ∧ (G i).top a b≤H
  apart : ∀ i j, i≠j → Apart a b (G i) (G j)

def group (G : ι → Block) (t : Bool) := univ.filter (fun i => (G i).turned=t)

private theorem tall (ha : 0<a) (hb : 0<b) (d : ℕ) (z : Block) {Y : ℕ}
    (h : z.top a b≤Y) :
    (band a b d z).high (if z.turned then d+1 else d)≤liftAt b a (d+1) d Y := by
  cases e : z.turned
  · simpa [band,Band.high,e] using
      (AxisChange.extend (c:=d+1) (d:=d) (i:=0) (j:=z.rows) (x:=z.y) (y:=Y) hb ha
        (by simpa [Block.top,size,e] using h))
  · simpa [band,Band.high,e] using
      (AxisChange.extend (c:=d+1) (d:=d) (i:=z.rows) (j:=0) (x:=z.y) (y:=Y) hb ha
        (by simpa [Block.top,size,e] using h))

private theorem no_overlap (ha : 0<a) (hb : 0<b) (d : ℕ) (p : Arrangement W H a b k l G)
    (C D : Finset ι) (x : ∀ i ∈ C, (G i).turned=false)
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
  have clear : (↑(S ∪ T) : Set ι).PairwiseDisjoint A := by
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
    (hy : FitsInto H b a (Stairs.height d) (d+1) d) (p : Arrangement W H a b k l G) :
    Trace U d u v k l (group G false) (group G true) (band a b d ∘ G) := by
  let C := univ.filter (fun i => (G i).turned=false)
  let D := univ.filter (fun i => (G i).turned=true)
  have x (i) (hi : i ∈ C) := (mem_filter.mp hi).2
  have y (i) (hi : i ∈ D) := (mem_filter.mp hi).2
  have up (i) := (tall ha hb d (G i) (p.inside i).2).trans (within hy le_rfl)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [disjoint_left]
    intro i f g
    exact Bool.false_ne_true ((x i f).symm.trans (y i g))
  · unfold group
    rw [sum_filter]
    exact p.h
  · unfold group
    rw [sum_filter]
    exact p.v
  · intro i hi
    simpa only [Function.comp_apply,x i hi,Bool.false_eq_true,if_false] using up i
  · intro i hi
    simpa only [Function.comp_apply,y i hi,if_true] using up i
  · intro t
    rw [mul_comm u,mul_comm v]
    exact wx _ _ (no_overlap ha hb d p C D x y t)

variable {m : ℕ} {R : Fin m → Run}

private theorem pairwise (hb : 0<b) (good : ∀ z, (R z).check W H a b=true)
    (no : ∀ i j, i≠j → collide a b (R i) (R j)=false)
    (x y : Σ z, Fin (R z).times) (ne : x≠y) :
    Apart a b (expand R b x) (expand R b y) := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  have low : ValidIndex (R i) u.val := (R i).valid u
  have high : ValidIndex (R j) v.val := (R j).valid v
  apply separate (good i) (good j) low high
  by_cases same : i=j
  · subst j
    apply self (good i) low high
    intro e
    have eq : u=v := Fin.ext (by exact_mod_cast e)
    exact ne (by rw [eq])
  · intro crossed
    have h := (collide_iff hb (good i) (good j)).mpr ⟨_,_,low,high,crossed⟩
    rw [no i j same] at h
    contradiction

theorem arrange (h : check W H a b k l R=true) :
    Arrangement W H a b k l (expand R b) := by
  rw [check,decide_eq_true_eq] at h
  obtain ⟨_,hb,good,no,x,y⟩ := h
  refine ⟨?_,?_,?_,pairwise hb good no⟩
  · have X := (total good false).trans x
    omega
  · have Y := (total good true).trans y
    omega
  · intro i
    have f := (R i.1).valid i.2
    exact Run.inside (good _) f.1 f.2

def side (R : Fin m → Run) (t : Bool) := univ.filter (fun i => (R i).turned=t)

theorem group_card (R : Fin m → Run) (b : ℕ) (t : Bool) :
    (group (expand R b) t).card=∑ i ∈ side R t, (R i).times := by
  have eq : (group (expand R b) t).card=∑ i : Σ z, Fin (R z).times,
      (if (R i.1).turned=t then 1 else 0) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [eq,Fintype.sum_sigma,side,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : (R i).turned=t <;> simp [e]

#print axioms trace
#print axioms arrange
#print axioms group_card
end PalletLoading.Support.Sampling.Profile.Runs.Projection
