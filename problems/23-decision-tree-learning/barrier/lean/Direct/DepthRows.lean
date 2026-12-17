import Direct.DepthTop

/-! A depth r+k tree with at least k^t distinct width t primes,
using r address bits and t disjoint rows of k coordinates. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth.Address

set_option maxHeartbeats 1800000

abbrev Key (r : ℕ) := Fin r → Bool
abbrev Wire (r t k : ℕ) := Fin r ⊕ Fin t × Fin k

variable {r t k : ℕ} {u : Fin t} {v : Fin k}

def address (j : Fin r) : Wire r t k := Sum.inl j
def cell (i : Fin t) (j : Fin k) : Wire r t k := Sum.inr (i,j)

def pick (x : Input (Wire r t k)) : Key r := fun j => x (address j)
def row (i : Fin t) (x : Input (Wire r t k)) :=
  decide (∃ j, x (cell i j) = true)

def answer (sel : Key r → Fin t) : Fn (Wire r t k) := fun x => row (sel (pick x)) x

theorem selector (tr : 0 < t) (enough : t ≤ 2^r) :
    ∃ sel : Key r → Fin t, Function.Surjective sel := by
  have l : Fintype.card (Fin t) ≤ Fintype.card (Key r) := by
    simpa only [Key,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using enough
  let e := fun j : Fin t =>
    (Fintype.equivFin (Key r)).symm (Fin.castLE (by simpa using l) j)
  have inj : Function.Injective e := by
    intro i j h
    have te := (Fintype.equivFin (Key r)).symm.injective h
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card (Key r)) => x.val) te)
  letI : Nonempty (Fin t) := ⟨⟨0,tr⟩⟩
  exact ⟨Function.invFun e,(Function.leftInverse_invFun inj).surjective⟩

def zero (r t k : ℕ) : Input (Wire r t k) := fun _ => false

def readRow (i : Fin t) : UniformBarrier.Tree (Wire r t k) :=
  segment (fun y => .leaf (row i y)) (zero r t k)
    ((univ : Finset (Fin k)).image (cell i)).toList

theorem read_row (i : Fin t) (x : Input (Wire r t k)) :
    (readRow i).run x = row i x := by
  rw [readRow,segment_run,toList_toFinset,UniformBarrier.Tree.run]
  unfold row
  have eq : ∀ j : Fin k, fixBits (univ.image (cell (r := r) i)) x (zero r t k) (cell i j) =
      x (cell i j) := fun j => if_pos (mem_image.mpr ⟨_,mem_univ j,rfl⟩)
  simp only [eq]

theorem row_cost (i : Fin t) : height (readRow (r := r) (k := k) i) ≤ k := by
  unfold readRow
  apply le_trans (segment_cost _ _ _ 0 (fun _ => le_rfl))
  rw [Nat.add_zero,length_toList]
  exact card_image_le.trans (by simp)

def tree (sel : Key r → Fin t) : UniformBarrier.Tree (Wire r t k) :=
  segment (fun y => readRow (sel (pick y))) (zero r t k)
    ((univ : Finset (Fin r)).image address).toList

theorem eval (sel : Key r → Fin t) :
    (tree (k := k) sel).run = answer sel := by
  funext x
  rw [tree,segment_run,toList_toFinset,read_row]
  have eq : pick (fixBits (univ.image address) x (zero r t k)) = pick x := by
    funext i
    exact if_pos (mem_image.mpr ⟨_,mem_univ i,rfl⟩)
  rw [eq,answer]

theorem cost (sel : Key r → Fin t) : height (tree (k := k) sel) ≤ r+k := by
  unfold tree
  apply le_trans (segment_cost _ _ _ k (fun _ => row_cost _))
  rw [length_toList]
  exact Nat.add_le_add_right (card_image_le.trans (by simp)) _

def mask (g : Fin t → Fin k) : Finset (Wire r t k) := univ.image (fun i => cell i (g i))

theorem mem_mask (g : Fin t → Fin k) (i : Fin t) :
    cell i (g i) ∈ mask (r := r) g := mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem size (g : Fin t → Fin k) : (mask (r := r) g).card = t := by
  have one : Function.Injective (fun i => cell (r := r) i (g i)) := by
    intro i j same
    exact congrArg Prod.fst (Sum.inr.inj same)
  rw [mask,card_image_of_injective _ one,card_univ,Fintype.card_fin]

theorem distinct (r t k : ℕ) : Function.Injective (mask (r := r) (t := t) (k := k)) := by
  intro g h e
  funext i
  have p := mem_mask (r := r) g i
  rw [e] at p
  obtain ⟨j,_,same⟩ := mem_image.mp p
  have eq : j = i := congrArg Prod.fst (Sum.inr.inj same)
  subst j
  exact (congrArg Prod.snd (Sum.inr.inj same)).symm

def blank (w : Key r) (i : Fin t) : Input (Wire r t k)
  | .inl j => w j
  | .inr (a,_) => decide (a ≠ i)

theorem all_primes (sel : Key r → Fin t) (onto : Function.Surjective sel)
    (g : Fin t → Fin k) :
    Prime (answer sel) (mask g) (fun _ => true) := by
  have yes : ∀ x : Input (Wire r t k), Agrees (mask g) x (fun _ => true) →
      answer sel x = true := by
    intro x h
    exact decide_eq_true ⟨g _,h _ (mem_mask _ _)⟩
  have t0 := yes (fun _ => true) fun _ _ => rfl
  refine ⟨fun x e => (yes _ e).trans t0.symm,?_⟩
  intro S le mono j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  by_contra no
  obtain ⟨w,e⟩ := onto i
  let z := blank (k := k) w i
  have a : Agrees S z (fun _ => true) := by
    intro j mem
    obtain ⟨l,_,rfl⟩ := mem_image.mp (le mem)
    have ne : l ≠ i := by rintro rfl; contradiction
    exact decide_eq_true ne
  have h := (mono z a).trans t0
  have key : pick z = w := rfl
  rw [answer,key,e,row] at h
  obtain ⟨l,bad⟩ := of_decide_eq_true h
  simp [z,blank,cell] at bad

theorem many (r t k : ℕ) (tr : 0 < t) (enough : t ≤ 2^r) :
    ∃ (T : UniformBarrier.Tree (Wire r t k)) (P : (Fin t → Fin k) → Finset (Wire r t k)),
      height T ≤ r+k ∧ Function.Injective P ∧
      (∀ g, (P g).card = t ∧ Prime T.run (P g) (fun _ => true)) ∧
      Fintype.card (Fin t → Fin k) = k^t := by
  obtain ⟨sel,onto⟩ := selector tr enough
  refine ⟨tree sel,mask,cost sel,distinct _ _ _,?_,by simp [Fintype.card_fun]⟩
  intro g
  rw [eval]
  exact ⟨size g,all_primes sel onto g⟩

end Direct.Primes.Depth.Address
