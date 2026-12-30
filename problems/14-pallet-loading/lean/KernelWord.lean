import GridCertificate
import Mathlib.Data.Finset.Max

/-! Three symbols encode rotations and unit vacancies. The next origin
is always the lowest free cell, with ties settled by the smallest x.
The decoder need not receive coordinates or tile indices. -/

namespace PalletLoading.Waste.Word
open Finset Lines Grids

abbrev Cell := ℕ × ℕ

variable {S T : Finset Cell} {p q : Box} {W H a b n k : ℕ}

private def low (S : Finset Cell) (h : S.Nonempty) : ℕ :=
  (S.image Prod.snd).min' (h.image _)

private theorem low_mem (S : Finset Cell) (h : S.Nonempty) :
    (S.filter fun z => z.2=low S h).Nonempty := by
  obtain ⟨z,hz,e⟩ := mem_image.mp ((S.image Prod.snd).min'_mem (h.image _))
  exact ⟨z,mem_filter.mpr ⟨hz,e⟩⟩

def first (S : Finset Cell) (h : S.Nonempty) : Cell :=
  (((S.filter fun z => z.2=low S h).image Prod.fst).min' ((low_mem S h).image _),low S h)

theorem first_mem (h : S.Nonempty) : first S h ∈ S := by
  obtain ⟨z,hz,e⟩ := mem_image.mp
    (((S.filter fun z => z.2=low S h).image Prod.fst).min'_mem ((low_mem S h).image _))
  obtain ⟨mem,v⟩ := mem_filter.mp hz
  have eq : z=first S h := Prod.ext e v
  exact eq ▸ mem

theorem corner (h : S.Nonempty) (sub : p.cells ⊆ S) (hit : first S h ∈ p.cells) :
    (first S h).1=p.x ∧ (first S h).2=p.y := by
  have x := axis_mem.mp (mem_product.mp hit).1
  have y := axis_mem.mp (mem_product.mp hit).2
  have base : (p.x,p.y) ∈ S := by
    apply sub
    simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
    omega
  have yt : low S h≤p.y :=
    min'_le _ _ (show p.y∈S.image Prod.snd from mem_image.mpr ⟨_,base,rfl⟩)
  have eq : p.y=low S h := le_antisymm y.1 yt
  have m : p.x ∈ (S.filter fun z => z.2=low S h).image Prod.fst :=
    mem_image.mpr ⟨(p.x,p.y),mem_filter.mpr ⟨base,eq⟩,rfl⟩
  exact ⟨le_antisymm (min'_le _ _ m) x.1,eq.symm⟩

inductive Letter where
  | tall
  | wide
  | hole
  deriving DecidableEq, Repr

def tile (a b : ℕ) (z : Cell) (s : Letter) : Box :=
  match s with
  | .tall => ⟨z.1,z.2,a,b⟩
  | .wide => ⟨z.1,z.2,b,a⟩
  | .hole => ⟨z.1,z.2,1,1⟩

def cost : Letter → ℕ
  | .hole => 0
  | _ => 1

/-- The running count is the number of tiles still requested.
Each accepted step removes all cells of its piece. -/
def read (a b : ℕ) : List Letter → Finset Cell → ℕ → Bool
  | [], S, n => decide (S=∅ ∧ n=0)
  | s::tail, S, n =>
    if h : S.Nonempty then
      let p := tile a b (first S h) s
      decide (cost s≤n ∧ p.cells ⊆ S) && read a b tail (S \ p.cells) (n-cost s)
    else false

def check (W H a b n K : ℕ) (word : List Letter) : Bool :=
  decide (0<a ∧ 0<b ∧ W*H=n*(a*b)+K ∧ word.length=n+K) &&
  read a b word (board W H).cells n

def Shape (a b : ℕ) (p : Box) : Prop :=
  (p.w=a ∧ p.h=b) ∨ (p.w=b ∧ p.h=a)

def Packed (a b n : ℕ) (S : Finset Cell) : Prop :=
  ∃ P : Fin n → Box, (∀ i, Shape a b (P i)) ∧
    (∀ i, (P i).cells⊆S) ∧ ∀ i j, i≠j → Disjoint (P i).cells (P j).cells

theorem Packed.enlarge (h : Packed a b n S) (u : S⊆T) : Packed a b n T := by
  obtain ⟨P,d,f,s⟩ := h
  exact ⟨P,d,fun i => (f i).trans u,s⟩

private theorem prepend (shape : Shape a b p) (fits : p.cells ⊆ S)
    (tail : Packed a b n (S \ p.cells)) : Packed a b (n+1) S := by
  obtain ⟨P,d,f,s⟩ := tail
  have sep (i) : Disjoint p.cells (P i).cells := by
    rw [disjoint_left]
    exact fun _ hp hv => (mem_sdiff.mp (f i hv)).2 hp
  refine ⟨Fin.cases p P,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact shape
    | succ i => exact d i
  · intro i
    cases i using Fin.cases with
    | zero => exact fits
    | succ i => exact (f i).trans sdiff_subset
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact sep _
    · exact (sep _).symm
    · exact s _ _ (fun eq => ne (congrArg Fin.succ eq))

private theorem accepted {w : List Letter} (h : read a b w S n=true) :
    Packed a b n S := by
  induction w generalizing S n with
  | nil =>
    simp only [read,decide_eq_true_eq] at h
    rw [h.2]
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons s tail ih =>
    rw [read] at h
    split at h
    · rename_i pos
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨enough,sub⟩,ok⟩ := h
      have t := ih ok
      cases s with
      | hole => exact t.enlarge sdiff_subset
      | tall =>
        have part := prepend (a:=a) (b:=b) (Or.inl ⟨rfl,rfl⟩) sub t
        simp only [cost] at enough part
        rwa [Nat.sub_add_cancel enough] at part
      | wide =>
        have part := prepend (a:=a) (b:=b) (Or.inr ⟨rfl,rfl⟩) sub t
        simp only [cost] at enough part
        rwa [Nat.sub_add_cancel enough] at part
    · contradiction

private theorem sizes (ha : 0<a) (hb : 0<b) (h : Shape a b p) :
    0<p.w ∧ 0<p.h := by unfold Shape at h; omega

private theorem inside (ha : 0<a) (hb : 0<b) (h : Shape a b p)
    (fit : p.cells ⊆ (board W H).cells) : Within W H p := by
  have dim := sizes ha hb h
  have hi : (p.x+p.w-1,p.y+p.h-1) ∈ p.cells := by
    simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
    omega
  have e := fit hi
  simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem,board] at e
  unfold Within
  omega

private theorem separate (ha : 0<a) (hb : 0<b) (h : Shape a b p) (g : Shape a b q)
    (dis : Disjoint p.cells q.cells) : Apart p q := by
  have dim := sizes ha hb h
  have size := sizes ha hb g
  by_contra bad
  unfold Apart at bad
  let z : Cell := (max p.x q.x,max p.y q.y)
  apply (disjoint_left.mp dis) (a:=z) <;>
    simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem,z] <;> omega

theorem sound {w : List Letter} (h : check W H a b n k w=true) :
    RealPacks W H a b n := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb,_,_⟩,ok⟩ := h
  obtain ⟨P,d,f,s⟩ := accepted ok
  apply real_iff_nat.mpr
  refine ⟨fun i => (P i).w,fun i => (P i).h,fun i => (P i).x,fun i => (P i).y,d,
    fun i => inside ha hb (d i) (f i),?_⟩
  exact fun i j ne => separate ha hb (d i) (d j) (s i j ne)

#print axioms corner
#print axioms sound
end PalletLoading.Waste.Word
