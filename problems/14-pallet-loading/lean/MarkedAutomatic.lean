import MarkedBits

/-! Automatic selection of the columns meeting a vacancy. A decoded
coordinate list determines all marks. Every removed cell has a simple
route to the bottom edge consisting entirely of removed cells. -/
namespace PalletLoading.Marked.Serial
open List Lines

variable {a b W H d n K : ℕ} {B : Fin n → Box}

def touched (coords : History) (t : ℕ) := decide (along t coords ≠ [])

/-- Automatic sweep. The coordinate list is parsed once. -/
def automatic (a b W H d K : ℕ) (bs : Data) : Option (History × List Profile × Data) := do
  let (coords,rest) ← getPairs d K bs
  let (out,tail) ← read a b d (H/(a*b)) 0 startView beginSweep
    ((range W).map (sideInfo H (touched coords) coords)) rest
  return (coords,out,tail)

def marksFor (B : Fin n → Box) (a b W H : ℕ) :=
  touched (points B a b W H (fun _ => false))

theorem select_positions (B : Fin n → Box) (a b W H t : ℕ) (ht : t < W) :
    marksFor B a b W H t = true ↔
      vacancy a b (column B a b H (marksFor B a b W H) t).primary ≠ [] := by
  unfold marksFor touched
  rw [points,along_eq _ nodup_range (mem_range.mpr ht),decide_eq_true_eq]
  rfl

theorem mark_le (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (area : W*H = n*(a*b)+K) :
    ((range W).filter (marksFor B a b W H)).length ≤ K := by
  let sel := marksFor B a b W H
  have step (ts : List ℕ) (ok : ∀ t ∈ ts, t < W) :
      (ts.filter sel).length ≤ vacancies a b ((ts.map (column B a b H sel)).map Row.primary) := by
    induction ts with
    | nil => exact le_rfl
    | cons t ts ih =>
      have ot := ok t (by simp)
      specialize ih (fun j hj => ok j (mem_cons_of_mem _ hj))
      rw [map_cons,map_cons,vacancies,filter_cons]
      split
      next yes =>
        have hh : 0 < (vacancy a b (column B a b H sel t).primary).length :=
          length_pos_iff.mpr ((select_positions B a b W H t ot).mp yes)
        rw [length_cons]
        omega
      next => omega
  exact (step (range W) (fun _ hm => mem_range.mp hm)).trans
    (blank_count pa pb g area sel).le

theorem automatic_correct (pa : 0 < a) (ab : a ≤ b) (cop : a.Coprime b)
    (dw : W < 2^d) (dh : H < 2^d) (db : b < 2^d) (g : Good B W H a b)
    (area : W*H = n*(a*b)+K) (tail : Data) :
    let sel := marksFor B a b W H
    let rs := columns B a b W H sel
    automatic a b W H d K (payload B a b W H d sel ++ tail) =
      some (points B a b W H sel,(rs.filter Row.marked).map Row.profile,tail) := by
  have pb := pa.trans_le ab
  let sel := marksFor B a b W H
  have eq : touched (points B a b W H sel) = sel := by
    unfold sel marksFor
    rfl
  have short := short_points pa pb g dw dh sel
  have viewEq := read_views pa pb g sel
  change automatic a b W H d K (payload B a b W H d sel ++ tail) =
    some (points B a b W H sel,((columns B a b W H sel).filter Row.marked).map Row.profile,tail)
  rw [← point_count pa pb g area sel]
  simp only [automatic,payload,append_assoc,getPairs_putPairs short,eq,
    Option.bind_eq_bind,Option.some_bind,viewEq]
  have body := recover_stream pa pb cop (ab.trans_lt db) db dh (column_uniform pa pb g sel)
    (column_bound pa pb g sel) tail
  dsimp only at body
  rw [body]
  rfl

def Saved (B : Fin n → Box) (sel : ℕ → Bool) (i : Fin n) : Prop :=
  ∃ t ∈ (B i).xs, sel t = true

def Removed (B : Fin n → Box) (W H : ℕ) (sel : ℕ → Bool) (p : ℕ × ℕ) : Prop :=
  p ∈ missing B W H ∨ ∃ i, Saved B sel i ∧ p ∈ (B i).cells

theorem in_board {sel : ℕ → Bool} {p : ℕ × ℕ}
    (g : Good B W H a b) (hm : Removed B W H sel p) : p.1 < W ∧ p.2 < H := by
  have present : p ∈ (board W H).cells := by
    rcases hm with gap|⟨i,_,tile⟩
    · exact (Finset.mem_sdiff.mp gap).1
    · exact g.sub (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,tile⟩)
  simpa [board,Box.cells,Box.xs,Box.ys,axis_mem] using present

theorem marked_removed {sel : ℕ → Bool} {x y : ℕ}
    (hx : x < W) (hy : y < H) (mark : sel x = true) :
    Removed B W H sel (x,y) := by
  by_cases member : (x,y) ∈ cover B
  · obtain ⟨i,_,inside⟩ := Finset.mem_biUnion.mp member
    exact Or.inr ⟨i,⟨x,(Finset.mem_product.mp inside).1,mark⟩,inside⟩
  · exact Or.inl (Finset.mem_sdiff.mpr
      ⟨by simp [board,Box.cells,Box.xs,Box.ys,axis_mem,hx,hy],member⟩)

/-- The residual cells are precisely the union of the unreserved tiles. -/
theorem residual {sel : ℕ → Bool} {p : ℕ × ℕ}
    (g : Good B W H a b) (inside : p ∈ (board W H).cells) :
    ¬ Removed B W H sel p ↔ ∃ i, ¬ Saved B sel i ∧ p ∈ (B i).cells := by
  constructor
  · intro no
    have covered : p ∈ cover B := by
      by_contra absent
      exact no (Or.inl (Finset.mem_sdiff.mpr ⟨inside,absent⟩))
    obtain ⟨i,_,tile⟩ := Finset.mem_biUnion.mp covered
    exact ⟨i,fun bad => no (Or.inr ⟨i,bad,tile⟩),tile⟩
  · rintro ⟨i,unsaved,mem⟩ (gap|⟨j,taken,hit⟩)
    · exact (Finset.mem_sdiff.mp gap).2
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,mem⟩)
    · have ne : i ≠ j := by intro eq; subst j; exact unsaved taken
      exact Finset.disjoint_left.mp (g.sep i j ne) mem hit

/-- For a removed cell use a horizontal segment within the tile,
possibly of length zero, followed by an entire marked column. The
column contains a route by adjacent cells to the outside. -/
theorem to_boundary (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (x y : ℕ) (gone : Removed B W H (marksFor B a b W H) (x,y)) :
    let sel := marksFor B a b W H
    y < H ∧ ∃ t < W, sel t = true ∧
      (∀ j, min x t ≤ j → j ≤ max x t → Removed B W H sel (j,y)) ∧
      ∀ j < H, Removed B W H sel (t,j) := by
  obtain ⟨xw,yh⟩ := in_board g gone
  dsimp only
  refine ⟨yh,?_⟩
  let sel := marksFor B a b W H
  rcases gone with gap|⟨i,⟨t,tx,mark⟩,mem⟩
  · have present := (vacant_column pa pb g sel xw).mpr gap
    have mark := (select_positions B a b W H x xw).mpr (ne_nil_of_mem present)
    refine ⟨x,xw,mark,?_,fun j hj => marked_removed xw hj mark⟩
    intro j lo hi
    rw [min_self] at lo
    rw [max_self] at hi
    rw [le_antisymm hi lo]
    exact Or.inl gap
  · have tw : t < W := by simpa [board] using (axis_mem.mp (g.xL i tx)).2
    refine ⟨t,tw,mark,?_,fun j hj => marked_removed tw hj mark⟩
    intro j lo hi
    obtain ⟨ix,iy⟩ := Finset.mem_product.mp mem
    have xt := axis_mem.mp ix
    have tt := axis_mem.mp tx
    exact Or.inr ⟨i,⟨t,tx,mark⟩,Finset.mem_product.mpr
      ⟨axis_mem.mpr ⟨by omega,by omega⟩,iy⟩⟩

end PalletLoading.Marked.Serial
