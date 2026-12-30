import RAMData

/-! Geometric phase in the register model. One pass costs at most
eight scalar actions per cell, with an extra slot for the boundary.
The eight-pass allowance of the equivalent minimum-fold checker is
charged in full for each attempted step. Trace rows include the tile
endpoints, set sizes, areas and remaining count, even on failure. -/

namespace PalletLoading.Waste.RAM.Scan
open Word Lines Finset

variable {a b W H i n : ℕ} {S : Finset Cell}

def finalRow (S : Finset Cell) (n : ℕ) : Trace :=
  Trace.row (8*(S.card+1)) [S.card,n]

def row (a b : ℕ) (s : Letter) (S T : Finset Cell) (p : Box) (n : ℕ) :=
  Trace.row (64*(S.card+1)) [a,b,n,cost s,n-cost s,S.card,T.card,
    p.x,p.y,p.w,p.h,p.x+p.w,p.y+p.h,p.w*p.h,T.card+p.w*p.h]

def read (a b : ℕ) : List Letter → Finset Cell → ℕ → Bool × Trace
  | [], S, n => (decide (S=∅ ∧ n=0),finalRow S n)
  | s::tail, S, n =>
    if h : S.Nonempty then
      let p := tile a b (Quick.next S h) s
      let T := Quick.remove S p
      let step := row a b s S T p n
      if cost s≤n ∧ T.card+p.w*p.h=S.card then
        let r := read a b tail T (n-cost s)
        (r.1,step.join r.2)
      else (false,step)
    else (false,Trace.row 8 [n,0])

theorem read_eq (a b : ℕ) (w : List Letter) (S : Finset Cell) (n : ℕ) :
    (read a b w S n).1=(Quick.meter a b w S n).1 ∧
    (read a b w S n).2.steps=8*(Quick.meter a b w S n).2 := by
  induction w generalizing S n with
  | nil => exact ⟨rfl,rfl⟩
  | cons s w ih =>
    rw [read,Quick.meter]
    split
    · rename_i h
      let p := tile a b (Quick.next S h) s
      let T := Quick.remove S p
      have u := ih T (n-cost s)
      dsimp only
      split
      · refine ⟨u.1,?_⟩
        change 64*(S.card+1)+(read a b w T (n-cost s)).2.steps =
          8*(8*(S.card+1)+(Quick.meter a b w T (n-cost s)).2)
        rw [u.2]
        ring
      · refine ⟨rfl,?_⟩
        change 64*(S.card+1)=8*(8*(S.card+1))
        ring
    · exact ⟨rfl,rfl⟩

/-- Every coordinate read by a filter or minimum fold is a board
coordinate. Every intermediate sublist has at most the board area. -/
theorem resident (hw : Fits i W) (hh : Fits i H) (sub : S⊆range W ×ˢ range H) :
    Fits (i+i) S.card ∧ ∀ z∈S, Fits i z.1 ∧ Fits i z.2 := by
  have cells := card_le_card sub
  rw [card_product,card_range,card_range] at cells
  refine ⟨(hw.times hh).down cells,?_⟩
  intro z hz
  obtain ⟨x,y⟩ := mem_product.mp (sub hz)
  exact ⟨hw.down (mem_range.mp x).le,hh.down (mem_range.mp y).le⟩

private theorem tile_ok {z : Cell} (s : Letter) (hi : 0<i) (ha : Fits i a) (hb : Fits i b)
    (x : Fits i z.1) (y : Fits i z.2) :
    let p := tile a b z s
    Fits i (cost s) ∧ Fits i p.x ∧ Fits i p.y ∧ Fits i p.w ∧ Fits i p.h := by
  cases s with
  | tall => exact ⟨one_fit hi,x,y,ha,hb⟩
  | wide => exact ⟨one_fit hi,x,y,hb,ha⟩
  | hole => exact ⟨nil_fit _,x,y,one_fit hi,one_fit hi⟩

theorem read_peak (hi : 0<i) (hw : Fits i W) (hh : Fits i H)
    (ha : Fits i a) (hb : Fits i b) (w : List Letter) (hn : Fits i n)
    (sub : S⊆range W ×ˢ range H) :
    Fits (8*(i+1)) (read a b w S n).2.peak := by
  induction w generalizing S n with
  | nil =>
    have size := (resident hw hh sub).1
    change Fits _ (finalRow S n).peak
    refine Trace.row_bound ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨size.up (by omega),hn.up (by omega)⟩
  | cons s w ih =>
    rw [read]
    split
    · rename_i h
      let z := Quick.next S h
      let p := tile a b z s
      let T := Quick.remove S p
      have mem : z∈S := by rw [show z=first S h from Quick.next_eq _ _]; exact first_mem _
      obtain ⟨size,coords⟩ := resident hw hh sub
      obtain ⟨u,v⟩ := coords _ mem
      have costTile : Fits i (cost s) ∧ Fits i p.x ∧ Fits i p.y ∧ Fits i p.w ∧ Fits i p.h :=
        tile_ok s hi ha hb u v
      obtain ⟨e,x,y,l,r⟩ := costTile
      have down : T⊆S := filter_subset _ _
      have reduced := size.down (card_le_card down)
      have remain := hn.down (Nat.sub_le n (cost s))
      have peak : Fits (8*(i+1)) (row a b s S T p n).peak := by
        refine Trace.row_bound ?_
        simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
        exact ⟨ha.up (by omega),hb.up (by omega),hn.up (by omega),e.up (by omega),
          remain.up (by omega),size.up (by omega),reduced.up (by omega),
          x.up (by omega),y.up (by omega),l.up (by omega),r.up (by omega),
          (x.plus l).up (by omega),(y.plus r).up (by omega),(l.times r).up (by omega),
          (reduced.plus (l.times r)).up (by omega)⟩
      dsimp only
      split
      · exact Trace.join_bound peak (ih remain (down.trans sub))
      · exact peak
    · refine Trace.row_bound ?_
      simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨hn.up (by omega),nil_fit _⟩

#print axioms read_eq
#print axioms resident
#print axioms read_peak
end PalletLoading.Waste.RAM.Scan
