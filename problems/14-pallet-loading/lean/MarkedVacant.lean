import MarkedColumns

/-! The reconstruction uses the actual missing cells. A vacancy
coordinate can be obtained by filtering the global list of missing cells
at its first coordinate. -/
namespace PalletLoading.Marked
open List Lines

variable {a b W H n t y l top : ℕ} {B : Fin n → Box}

private theorem hole_run (a b l y k : ℕ) :
    y ∈ holes a b l (replicate k .empty) ↔ l ≤ y ∧ y < l+k := by
  unfold holes
  induction k generalizing l with
  | zero => simp [locate]
  | succ k ih =>
    rw [replicate_succ,locate]
    simp only [Piece.vacant,Piece.span,map_cons,mem_cons,ih]
    omega

private theorem hole_append (a b l y : ℕ) (u v : Pieces) :
    y ∈ holes a b l (u++v) ↔
    y ∈ holes a b l u ∨ y ∈ holes a b (l+height a b u) v := by
  simp [holes,locate_append]

private theorem shift_holes (g : Good B W H a b) (i : Fin n) (s : Profile) :
    holes a b (B i).y ((labelAt a b (B i)::s).map Entry.first) =
    holes a b ((B i).y+(B i).h) (s.map Entry.first) := by
  rcases kinds g i with ⟨wide,ha⟩|⟨nt,-,hb⟩
  · simp [holes,labelAt,wide,ha,Entry.first,locate,Piece.vacant,Piece.span]
  · simp [holes,labelAt,nt,hb,Entry.first,locate,Piece.vacant,Piece.span]

theorem vacant_draw (g : Good B W H a b) (is : List (Fin n))
    (dis : is.Pairwise (fun i j => (B i).y+(B i).h ≤ (B j).y))
    (lo : ∀ i ∈ is, l ≤ (B i).y)
    (hi : ∀ i ∈ is, (B i).y + (B i).h ≤ top)
    (ok : l ≤ top) :
    y ∈ holes a b l ((draw B a b top l is).map Entry.first) ↔
      l ≤ y ∧ y < top ∧ ∀ i ∈ is, y ∉ (B i).ys := by
  induction is generalizing l with
  | nil =>
    simp [draw,padding,Entry.first,hole_run,Nat.add_sub_of_le ok]
  | cons i is ih =>
    obtain ⟨above,apart⟩ := pairwise_cons.mp dis
    have lower := lo i (by simp)
    have upper := hi i (by simp)
    have later := ih apart above (fun j hj => hi j (mem_cons_of_mem _ hj)) upper
    have pre_height (k : ℕ) : height a b (replicate k .empty) = k := by
      induction k with
      | zero => rfl
      | succ k hk =>
        rw [replicate_succ,height_cons,Piece.span,hk,add_comm]
    rw [draw,padding,map_append,map_replicate,hole_append,
      show Entry.first Entry.hole = .empty from rfl,hole_run,pre_height,
      Nat.add_sub_of_le lower,shift_holes g,later,forall_mem_cons]
    constructor
    · rintro (early|late)
      · refine ⟨early.1,by omega,?_,?_⟩
        · intro mem
          have := axis_mem.mp mem
          omega
        intro j hj mem
        have h₁ := axis_mem.mp mem
        have h₂ := above j hj
        omega
      · refine ⟨by omega,late.2.1,?_,late.2.2⟩
        intro mem
        have := axis_mem.mp mem
        omega
    · rintro ⟨loy,ytop,no,rest⟩
      by_cases first : y < (B i).y
      · exact Or.inl ⟨loy,first⟩
      · have beyond : (B i).y+(B i).h ≤ y := by
          by_contra! bad
          exact no (axis_mem.mpr ⟨by omega,bad⟩)
        exact Or.inr ⟨beyond,ytop,rest⟩

theorem incident_iff (B : Fin n → Box) (i : Fin n) (t : ℕ) :
    i ∈ incident B t ↔ t ∈ (B i).xs := by
  simp [incident,sorted,across,Box.xs,axis_mem]

theorem vacant_window (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    {win : Window} (allowed : Covers B t win) :
    y ∈ vacancy a b (rowAt B a b t win).primary ↔
      win.lo ≤ y ∧ y < win.hi ∧ (t,y) ∉ cover B := by
  have hh := vacant_draw (y:=y) (l:=win.lo) (top:=win.hi) g (incident B t)
    (disjoint_y pa pb g t) (fun i hi => (allowed.2 i hi).1)
    (fun i hi => (allowed.2 i hi).2) allowed.1
  simp only [incident_iff] at hh
  simpa [cover,Box.cells] using hh

theorem vacant_column (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (select : ℕ → Bool) (ht : t < W) :
    y ∈ vacancy a b (column B a b H select t).primary ↔
      (t,y) ∈ missing B W H := by
  have hh := vacant_window (y:=y) pa pb g (full_window pa pb g t (select t))
  simpa [column,whole,missing,board,Box.cells,Box.xs,Box.ys,axis_mem,ht] using hh

theorem history_limits {w : ℕ} {u v : Word} {t : History} (ok : restore w u t = some v) :
    ∀ p ∈ t, p.1 ≤ v.length ∧ p.2 < w := by
  induction t generalizing u with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨i,j⟩
    have len := (restore_sound ok).2
    rw [restore] at ok
    split at ok
    next good =>
      rw [forall_mem_cons]
      exact ⟨⟨le_trans good.1 (by omega),good.2⟩,ih ok⟩
    next => contradiction

end PalletLoading.Marked
