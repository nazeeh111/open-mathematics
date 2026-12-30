import PeakPath

/-! On clean columns a family consists of selected vertical
projections and artificial unit intervals. This module projects
one such family to the residue circle and proves balance. -/
namespace PalletLoading.Central.Columns
open Finset Lines Samples Circle

variable {d Q n b u v m W H r x y z : ℕ} {Z : Fin n → Box} {D : ℕ → ℕ}

def cleanCols (d Q : ℕ) (D : ℕ → ℕ) :=
  (range (wall d Q)).filter (fun x => D (x%side d)=0)
def highs (d Q : ℕ) (Z : Fin n → Box) (D : ℕ → ℕ) :=
  (cleanCols d Q D).filter (fun x => J d Z x=1)
def flats (d Q : ℕ) (Z : Fin n → Box) (D : ℕ → ℕ) :=
  cleanCols d Q D \ highs d Q Z D

theorem high_iff :
    x∈highs d Q Z D ↔ x<wall d Q ∧ D (x%side d)=0 ∧ J d Z x=1 := by
  simp only [highs,cleanCols,mem_filter,mem_range,and_assoc]

theorem Clean.flat_low (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (f : x∈flats d Q Z D) : J d Z x=0 ∧ count Z x 19≤2 := by
  have fx := mem_sdiff.mp f
  obtain ⟨ix,zero⟩ := mem_filter.mp fx.1
  have small := mem_range.mp ix
  have pos : 0<side d := by unfold side; omega
  have one := (s.peaks h g (Nat.mod_lt x pos) zero
    (by simp [cols,res,axis_mem,small] : x∈cols (wall d Q) (side d) (x%side d))).1
  have no : J d Z x ≠ 1 := fun eq => fx.2 (mem_filter.mpr ⟨fx.1,eq⟩)
  have e := (counts h g small).2.1
  omega

def touch (Z : Fin n → Box) (i : Fin n) (x : ℕ) :=
  x ∈ (Z i).xs ∧ (Z i).w=19

instance (Z : Fin n → Box) (i : Fin n) (x : ℕ) : Decidable (touch Z i x) := by
  unfold touch
  infer_instance

def hits (Z : Fin n → Box) (I : Finset (Fin n)) (x : ℕ) :=
  (I.filter (fun i => touch Z i x)).card

theorem hits_eq (I : Finset (Fin n)) :
    hits Z I x = ∑ i ∈ I, if touch Z i x then (1:ℕ) else 0 := by
  rw [← sum_filter]
  simp [hits]

theorem hits_all : hits Z univ x=count Z x 19 := hits_eq _

theorem touch_between {i : Fin n} (xy : x≤y) (yz : y≤z)
    (left : touch Z i x) (right : touch Z i z) : touch Z i y := by
  have a := axis_mem.mp left.1
  have b := axis_mem.mp right.1
  exact ⟨axis_mem.mpr (by omega),left.2⟩

def histogram (Z : Fin n → Box) (I : Finset (Fin n)) (b p : ℕ) :=
  ∑ i ∈ I, if (Z i).x%b=p ∧ (Z i).w=19 then (1:ℕ) else 0

theorem hit_sweep (g : Good Z W H 19 b) (i : Fin n) :
    (∑ x ∈ cols W b r, if touch Z i x then (1:ℕ) else 0) =
      if (Z i).w=19 then sweep b ((Z i).x%b) 19 r else 0 := by
  by_cases w : (Z i).w=19
  · have same : (cols W b r).filter (fun x => x∈(Z i).xs) =
        res b r (Z i).xs := by
      ext x
      simp only [cols,res,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨g.xL i h.1,h.2⟩,h.1⟩⟩
    simp only [touch,w,and_true,if_true]
    rw [← sum_filter,same,res,sum_filter,Box.xs,w,axis,sum_image]
    · simp only [sweep,Nat.mod_add_mod]
    · intro j _ k _ eq
      exact Nat.add_left_cancel eq
  · simp [touch,w]

theorem project (g : Good Z W H 19 b) (hb : 0<b) (I : Finset (Fin n)) :
    load b (histogram Z I b) r=∑ x ∈ cols W b r,hits Z I x := by
  simp only [load,histogram,sum_mul,hits_eq]
  rw [sum_comm,sum_comm (s:=cols W b r)]
  refine sum_congr rfl fun i _ => ?_
  rw [hit_sweep g]
  by_cases w : (Z i).w=19
  · simp [w,ite_mul,sum_ite_eq,Nat.mod_lt _ hb]
  · simp [w]

/-- A selected family need only specify the coverage on clean
columns and the allowed locations of artificial units. -/
structure Choice (d Q : ℕ) (Z : Fin n → Box) (D : ℕ → ℕ)
    (I : Finset (Fin n)) (U : ℕ → ℕ) : Prop where
  valid : ∀ x∈cleanCols d Q D, hits Z I x + U x=J d Z x
  allowed : ∀ x<wall d Q, 0<U x → side d-30≤x%side d ∧ D (x%side d)=0

theorem Clean.balance (s : Clean d Q Z u v m D) (h : Case d Q)
    (g : Good Z (wall d Q) (roof d) 19 (side d))
    {I : Finset (Fin n)} {U : ℕ → ℕ} (c : Choice d Q Z D I U) :
    Balance (side d) v (histogram Z I (side d)) (sample d Q U) D := by
  have hb : 59≤side d := by have := h.size; unfold side; omega
  have info (r x : ℕ) (hx : x∈cols (wall d Q) (side d) r) :
      x<wall d Q ∧ x%side d=r := by
    simpa [cols,res,axis_mem] using hx
  refine ⟨hb,?_,?_⟩
  · intro r hr clean
    rw [project g (by omega),sample,← sum_add_distrib]
    have e : (∑ x ∈ cols (wall d Q) (side d) r, (hits Z I x + U x))=Jsum d Q Z r := by
      refine sum_congr rfl fun x hx => c.valid x ?_
      obtain ⟨ix,rem⟩ := info r x hx
      exact mem_filter.mpr ⟨mem_range.mpr ix,rem.symm ▸ clean⟩
    rw [e]
    by_cases sp : r<side d-30
    · rw [special,if_pos sp,add_zero]
      exact (s.ordinary_eq r hr clean (if_pos sp)).2
    · rw [special,if_neg sp]
      exact (s.special_eq r hr clean (if_neg sp)).2
  · intro r _ up
    by_contra bad
    have zero : sample d Q U r=0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨ix,rem⟩ := info r i hi
      by_contra! nz
      have z := c.allowed i ix (by omega)
      rw [rem] at z
      exact bad z
    omega

#print axioms Clean.flat_low
#print axioms project
#print axioms Clean.balance
end PalletLoading.Central.Columns
