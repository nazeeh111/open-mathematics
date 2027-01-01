import CellPeriods

/-!
Interval identities for an arbitrary virtual line. Each entry records
a length choice, a physical start and an extra flag. The starts are
checked against the partition, including intervals marked as dummies.
-/
namespace PalletLoading.Cells

structure Piece where
  kind : Bool
  start : ℕ
  extra : Bool

def width (a b : ℕ) (s : Bool) : ℕ := if s then a else b
def other (a b : ℕ) (s : Bool) : ℕ := if s then b else a

inductive Line (a b : ℕ) : ℕ → ℕ → List Piece → Prop
  | nil (p) : Line a b p p []
  | cons (e : Piece) {q : ℕ} {s : List Piece}
      (tail : Line a b (e.start + width a b e.kind) q s) :
      Line a b e.start q (e :: s)

variable {a b x p q u m W : ℕ} {e f : Piece} {s : List Piece}

theorem Line.le (h : Line a b p q s) : p ≤ q := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_trans (Nat.le_add_right _ _) ih

theorem Line.locate (h : Line a b p q s) (hf : f ∈ s) :
    Reaches a b f.start p ∧ f.start + width a b f.kind ≤ q := by
  induction h with
  | nil => simp at hf
  | cons e tail ih =>
    rcases List.mem_cons.mp hf with rfl|mem
    · exact ⟨⟨0,0,by simp⟩,tail.le⟩
    obtain ⟨⟨i,j,he⟩,hq⟩ := ih mem
    refine ⟨?_,hq⟩
    cases hk : e.kind with
    | false =>
      simp only [width,hk,Bool.false_eq_true,if_false] at he
      exact ⟨i,j+1,by rw [Nat.mul_succ]; omega⟩
    | true =>
      simp only [width,hk,if_true] at he
      exact ⟨i+1,j,by rw [Nat.mul_succ]; omega⟩

theorem Line.separate (cop : a.Coprime b) (bound : q < a*b)
    (tail : Line a b (e.start + width a b e.kind) q s) (hf : f ∈ s)
    (r : e.start % other a b e.kind = f.start % other a b e.kind) : False := by
  obtain ⟨⟨i,j,he⟩,hq⟩ := tail.locate hf
  have sm : f.start < a*b := by omega
  have le : e.start ≤ f.start := by omega
  obtain ⟨k,hk⟩ := (hits_iff _ _ _).mp ⟨le,r⟩
  cases ht : e.kind with
  | false =>
    simp [width,other,ht] at he hk
    have h0 : f.start = e.start+a*k+b*0 := by simpa using hk
    have h1 : f.start = e.start+a*i+b*(j+1) := by rw [Nat.mul_succ]; omega
    have := (unique_repr cop sm h0 h1).2
    omega
  | true =>
    simp [width,other,ht] at he hk
    have h0 : f.start = e.start+a*0+b*k := by simpa using hk
    have h1 : f.start = e.start+a*(i+1)+b*j := by rw [Nat.mul_succ]; omega
    have := (unique_repr cop sm h0 h1).1
    omega

def Piece.matches (e : Piece) (a b x : ℕ) : Prop :=
  e.start % other a b e.kind = x % other a b e.kind

theorem Line.unique (cop : a.Coprime b) (bound : q < a*b) (h : Line a b p q s)
    (he : e ∈ s) (hf : f ∈ s) (k : e.kind = f.kind)
    (u : e.matches a b x) (v : f.matches a b x) : e = f := by
  unfold Piece.matches at u v
  induction h with
  | nil => simp at he
  | cons z tail ih =>
    rcases List.mem_cons.mp he with e'|he'
    · subst e
      rcases List.mem_cons.mp hf with f'|hf'
      · exact f'.symm
      · rw [←k] at v
        exact False.elim (Line.separate cop bound tail hf' (u.trans v.symm))
    · rcases List.mem_cons.mp hf with f'|hf'
      · subst f
        rw [k] at u
        exact False.elim (Line.separate cop bound tail he' (v.trans u.symm))
      · exact ih bound he' hf'

def Interior (a b x : ℕ) (t : Bool) (s : List Piece) : Prop :=
  ∃ e ∈ s, e.extra = false ∧ e.kind = t ∧ e.matches a b x

theorem no_interior (cop : a.Coprime b) (bound : q < a*b) (h : Line a b p q s)
    (he : e ∈ s) (extra : e.extra = true) (key : e.matches a b x) :
    ¬ Interior a b x e.kind s := by
  rintro ⟨f,hf,hf',k,v⟩
  have e' := h.unique cop bound he hf k.symm key v
  rw [e',hf'] at extra
  contradiction

/-- The perpendicular dummy pins a threshold to false. -/
theorem near_pin (cop : a.Coprime b) (bound : q < a*b) (h : Line a b p q s)
    (he : e ∈ s) (extra : e.extra = true) (key : e.matches a b x)
    {start probe : ℕ} (selected : start ≤ probe → Interior a b x e.kind s) :
    probe < start :=
  Nat.lt_of_not_le (fun t => no_interior cop bound h he extra key (selected t))

/-- A far-end dummy pins a present slot to true in original coordinates. -/
theorem far_pin (cop : a.Coprime b) (bound : q < a*b) (h : Line a b p q s)
    (he : e ∈ s) (extra : e.extra = true) (key : e.matches a b x)
    {start probe : ℕ} (pos : 0 < m) (fit : start+u ≤ W) (deep : probe+m+u ≤ W)
    (res : start % m = probe % m)
    (selected : W-u-start ≤ W-m-u-probe → Interior a b x e.kind s) :
    start ≤ probe :=
  (reflect_pin pos fit deep res).2.mp (near_pin cop bound h he extra key selected)

end PalletLoading.Cells
