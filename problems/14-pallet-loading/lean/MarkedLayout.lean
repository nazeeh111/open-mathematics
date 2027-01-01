import MarkedBudget
import EmptyLines

/-! From ordinary packings to projected line profiles. We sort the tile
indices once, filter that list at each column, and pad the gaps by vacant
unit cells. No compatibility between consecutive columns is assumed. -/
namespace PalletLoading.Marked
open List Lines

variable {a b W H n t l : ℕ} {B : Fin n → Box}

def sorted (B : Fin n → Box) : List (Fin n) :=
  (finRange n).mergeSort fun i j => decide ((B i).y ≤ (B j).y)

def across (B : Fin n → Box) (t : ℕ) (i : Fin n) : Bool :=
  decide ((B i).x ≤ t ∧ t < (B i).x + (B i).w)

def incident (B : Fin n → Box) (t : ℕ) : List (Fin n) :=
  (sorted B).filter (across B t)

def origins (B : Fin n → Box) (b : ℕ) (orientation : Bool) :
    List (Fin n) → Origins
  | [] => []
  | i::is =>
    if (decide ((B i).w = b)) = orientation then
      ((B i).x,(B i).y)::origins B b orientation is
    else origins B b orientation is

/-- Each tile is counted exactly once, even when a = b. -/
theorem origin_count (B : Fin n → Box) (b : ℕ) (is : List (Fin n)) :
    (origins B b true is).length + (origins B b false is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases e : (B i).w = b <;> simp [origins,e] <;> omega

theorem kinds (g : Good B W H a b) (i : Fin n) :
    ((B i).w = b ∧ (B i).h = a) ∨
    ((B i).w ≠ b ∧ (B i).w = a ∧ (B i).h = b) := by
  rcases g.dir i with r|r <;> omega

theorem per_orientation (g : Good B W H a b) (is : List (Fin n)) (t : ℕ) :
    origins B b true (is.filter (across B t)) = (origins B b true is).filter (hit t b) ∧
    origins B b false (is.filter (across B t)) = (origins B b false is).filter (hit t a) := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    rcases kinds g i with ⟨wide,_⟩|⟨nt,tall,_⟩
    · have agreeA : hit t b ((B i).x,(B i).y) = across B t i := by simp [hit,across,wide]
      cases e : across B t i <;> simp [filter_cons,origins,wide,agreeA,e,ih.1,ih.2]
    · have agreeB : hit t a ((B i).x,(B i).y) = across B t i := by simp [hit,across,tall]
      cases e : across B t i <;> simp [filter_cons,origins,nt,agreeB,e,ih.1,ih.2]

private theorem order_y (B : Fin n → Box) :
    (sorted B).Pairwise (fun i j => (B i).y ≤ (B j).y ∧ i ≠ j) := by
  have y : (sorted B).Pairwise (fun i j => (B i).y ≤ (B j).y) := by
    unfold sorted
    have ord := sorted_mergeSort (le:=fun i j => decide ((B i).y ≤ (B j).y))
      (fun _ _ _ e f => decide_eq_true (le_trans (of_decide_eq_true e) (of_decide_eq_true f)))
      (fun i j => by simp [le_total]) (finRange n)
    simpa using ord
  have nd : (sorted B).Nodup :=
    (mergeSort_perm _ _).nodup_iff.mpr (nodup_finRange n)
  exact y.and nd

private theorem positive_y (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b) (i : Fin n) :
    0 < (B i).h := by rcases g.dir i with r|r <;> omega

theorem upper_bound (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b) (i : Fin n) :
    (B i).y + (B i).h ≤ H := by
  have pos := positive_y pa pb g i
  have top : (B i).y + (B i).h - 1 ∈ (B i).ys :=
    axis_mem.mpr ⟨by omega,by omega⟩
  have := axis_mem.mp (g.yL i top)
  omega

theorem disjoint_y (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b) (t : ℕ) :
    (incident B t).Pairwise (fun i j => (B i).y + (B i).h ≤ (B j).y) := by
  apply Pairwise.imp_of_mem _ ((order_y B).filter (across B t))
  intro i j hi hj rel
  have ix : t ∈ (B i).xs := axis_mem.mpr (of_decide_eq_true (mem_filter.mp hi).2)
  have jx : t ∈ (B j).xs := axis_mem.mpr (of_decide_eq_true (mem_filter.mp hj).2)
  by_contra! bad
  have iy : (B j).y ∈ (B i).ys := axis_mem.mpr ⟨rel.1,bad⟩
  have jy : (B j).y ∈ (B j).ys := axis_mem.mpr
    ⟨le_rfl,Nat.lt_add_of_pos_right (positive_y pa pb g j)⟩
  exact Finset.disjoint_left.mp (g.sep i j rel.2)
    (show (t,(B j).y) ∈ (B i).cells from Finset.mem_product.mpr ⟨ix,iy⟩)
    (Finset.mem_product.mpr ⟨jx,jy⟩)

def padding (k : ℕ) : Profile := replicate k Entry.hole

def labelAt (a b : ℕ) (p : Box) : Entry :=
  if p.w = b then .A (p.x % b) else .B (p.x % a)

def draw (B : Fin n → Box) (a b H : ℕ) (l : ℕ) : List (Fin n) → Profile
  | [] => padding (H-l)
  | i::is =>
    padding ((B i).y-l) ++ labelAt a b (B i) :: draw B a b H ((B i).y+(B i).h) is

private theorem locate_pad (h w l k : ℕ) (s : Pieces) :
    locate h w Piece.phase l (replicate k .empty ++ s) =
    locate h w Piece.phase (l+k) s := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [replicate_succ,cons_append,locate]
    simp only [Piece.span,Piece.phase]
    rw [ih,show l+1+k=l+(k+1) by omega]

private theorem height_pad (h w k : ℕ) : height h w (replicate k .empty) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ,height_cons,ih,Piece.span,add_comm]

private theorem draw_spec {top : ℕ} (g : Good B W H a b) (is : List (Fin n))
    (dis : is.Pairwise (fun i j => (B i).y + (B i).h ≤ (B j).y))
    (lo : ∀ i ∈ is, l ≤ (B i).y)
    (hi : ∀ i ∈ is, (B i).y + (B i).h ≤ top)
    (ok : l ≤ top) :
    let s := draw B a b top l is
    height a b (s.map Entry.first) = top-l ∧
    Fits a b (origins B b true is) l (s.map Entry.first) ∧
    Fits b a (origins B b false is) l (s.map Entry.second) := by
  induction is generalizing l with
  | nil =>
    have endPts (h w : ℕ) : locate h w Piece.phase l (replicate (top-l) .empty) = [] := by
      simpa [locate] using locate_pad h w l (top-l) []
    simp [draw,padding,Entry.first,Entry.second,Fits,height_pad,endPts,origins,signal]
  | cons i is ih =>
    obtain ⟨above,apart⟩ := pairwise_cons.mp dis
    have lower := lo i (by simp)
    have upper := hi i (by simp)
    have later := ih apart above (fun j hj => hi j (mem_cons_of_mem _ hj)) upper
    obtain ⟨sz,ea,eb⟩ := later
    have start : l + ((B i).y-l) = (B i).y := Nat.add_sub_of_le lower
    dsimp only
    rw [draw,padding,map_append,map_append,map_replicate,map_replicate,map_cons,map_cons,
      height_append,height_cons,sz,show Entry.first Entry.hole = .empty from rfl,
      show Entry.second Entry.hole = .empty from rfl,height_pad]
    unfold Fits at *
    rw [locate_pad,locate_pad,start]
    rcases kinds g i with ⟨wide,ha⟩|⟨nt,tall,hb⟩
    · simp only [labelAt,if_pos wide,Entry.first,Entry.second,locate,
        Piece.phase,Piece.span,origins,decide_eq_true wide,if_true,Bool.true_eq_false,if_false]
      simp only [ha] at ea eb upper ⊢
      rw [ea,eb]
      exact ⟨by omega,rfl,rfl⟩
    · simp only [labelAt,if_neg nt,Entry.first,Entry.second,locate,
        Piece.phase,Piece.span,origins,decide_eq_false nt,if_true,Bool.false_eq_true,if_false]
      simp only [hb] at ea eb upper ⊢
      rw [ea,eb]
      exact ⟨by omega,rfl,rfl⟩


structure Window where
  lo : ℕ
  hi : ℕ
  marked : Bool
  deriving Repr

/-- A moving line can be cropped at both ends so long as no tile
in this sweep is clipped. Taking [0,H) is always allowed. -/
def Covers (B : Fin n → Box) (t : ℕ) (win : Window) : Prop :=
  win.lo ≤ win.hi ∧
  ∀ i ∈ incident B t, win.lo ≤ (B i).y ∧ (B i).y + (B i).h ≤ win.hi

def rowAt (B : Fin n → Box) (a b t : ℕ) (win : Window) : Row :=
  ⟨win.lo,draw B a b win.hi win.lo (incident B t),win.marked⟩

def firstTiles (B : Fin n → Box) (b : ℕ) := origins B b true (sorted B)
def secondTiles (B : Fin n → Box) (b : ℕ) := origins B b false (sorted B)

theorem at_window (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    {win : Window} (ok : Covers B t win) :
    let r := rowAt B a b t win
    height a b r.primary.pieces = win.hi-win.lo ∧
    Fits a b ((firstTiles B b).filter (hit t b)) r.lo r.primary.pieces ∧
    Fits b a ((secondTiles B b).filter (hit t a)) r.lo r.secondary.pieces := by
  have spec := draw_spec g (incident B t) (l:=win.lo) (top:=win.hi) (disjoint_y pa pb g t)
    (fun i hi => (ok.2 i hi).1) (fun i hi => (ok.2 i hi).2) ok.1
  obtain ⟨e,f⟩ := per_orientation g (sorted B) t
  dsimp only [firstTiles,secondTiles]
  rw [← e,← f]
  exact spec

theorem full_window (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (t : ℕ) (mark : Bool) : Covers B t ⟨0,H,mark⟩ :=
  ⟨Nat.zero_le _,fun i _ => ⟨Nat.zero_le _,upper_bound pa pb g i⟩⟩

def linesAt (B : Fin n → Box) (a b t count : ℕ) (win : ℕ → Window) :=
  (range' t count).map (fun i => rowAt B a b i (win i))

theorem consecutive (pa : 0 < a) (pb : 0 < b) (g : Good B W H a b)
    (win : ℕ → Window) (t count : ℕ) (allowed : ∀ i, t ≤ i → i < t+count → Covers B i (win i)) :
    let rows := linesAt B a b t count win
    Consistent a b (firstTiles B b) t (rows.map Row.primary) ∧
    Consistent b a (secondTiles B b) t (rows.map Row.secondary) := by
  induction count generalizing t with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    have spec := at_window pa pb g (allowed t le_rfl (by omega))
    obtain ⟨as,bs⟩ := ih (t+1) (fun i lo hi => allowed i (by omega) (by omega))
    simp only [linesAt,range'_succ,map_cons,Consistent]
    exact ⟨⟨spec.2.1,as⟩,⟨spec.2.2,bs⟩⟩

theorem read_windows (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (g : Good B W H a b)
    (win : ℕ → Window) (count : ℕ) (allowed : ∀ i, i < count → Covers B i (win i)) :
    let rows := linesAt B a b 0 count win
    readRows a b (rows.map (header a b))
      (encode a b bottom (rows.map Row.primary))
      (encode b a bottom (rows.map Row.secondary)) =
    some ((rows.filter Row.marked).map Row.profile) := by
  have ok := consecutive pa pb g win 0 count (fun i _ hi => allowed i (by omega))
  exact readRows_correct (ps:=linesAt B a b 0 count win) (xs:=firstTiles B b) (ys:=secondTiles B b) pa pb cop ok

end PalletLoading.Marked
