import MarkedCut

/-! Connecting the one-line rule to actual coordinates.
The same list of tile origins, ordered along a line, is filtered at
every index. Width w is in the direction of the sweep. -/
namespace PalletLoading.Marked
open List

/-- An origin has coordinates (sweep index, position along the line). -/
abbrev Origins := List (ℕ × ℕ)

def hit (t w : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 ≤ t ∧ t < p.1+w)

def prior (t w : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < t ∧ t ≤ p.1+w)

def label (w : ℕ) (p : ℕ × ℕ) := (p.2,p.1%w)

def signal (w : ℕ) (tiles : Origins) : Slots := tiles.map (label w)

def Fits (h w : ℕ) (tiles : Origins) (l : ℕ) (s : Pieces) : Prop :=
  locate h w Piece.phase l s = signal w tiles

def excludes (c : ℕ) (p : ℕ × ℕ) : Bool := decide (p.2 ≠ c)

variable {h w c l q t x : ℕ} {s r : Pieces} {tiles : Origins}

theorem contacts (h w l : ℕ) (s : Pieces) :
    (locate h w Piece.phase l s).map Prod.snd = word s := by
  induction s generalizing l with
  | nil => rfl
  | cons z s ih =>
    cases z <;> simp [locate,Piece.phase,ih] <;> rfl

theorem Fits.valid (fit : Fits h w tiles l s) (pw : 0 < w) :
    Valid w (word s) := by
  rw [← contacts h w l,fit]
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hi
  obtain ⟨p,_,rfl⟩ := mem_map.mp hp
  exact Nat.mod_lt p.1 pw

theorem survivors (h w c l : ℕ) (s : Pieces) :
    kept h w c l s = (locate h w Piece.phase l s).filter (excludes c) := by
  unfold kept
  induction s generalizing l with
  | nil => rfl
  | cons z s ih =>
    cases z with
    | empty | other => simp [locate,Piece.phase,Piece.keep,ih]
    | tile j =>
      by_cases eq : j = c <;> simp [locate,Piece.phase,Piece.keep,excludes,eq,ih]

private theorem agree_one (t w : ℕ) (p : ℕ × ℕ) (ne : p.1%w ≠ t%w) :
    prior t w p = hit t w p := by
  have a : p.1 ≠ t := fun eq => ne (by rw [eq])
  have b : t ≠ p.1+w := by
    intro eq
    apply ne
    rw [eq,Nat.add_mod_right]
  have eq : (p.1 < t ∧ t ≤ p.1+w) ↔ (p.1 ≤ t ∧ t < p.1+w) := by omega
  simp [prior,hit,eq]

theorem agree (t w : ℕ) (tiles : Origins) :
    (signal w (tiles.filter (prior t w))).filter (excludes (t%w)) =
    (signal w (tiles.filter (hit t w))).filter (excludes (t%w)) := by
  unfold signal
  induction tiles with
  | nil => rfl
  | cons p tiles ih =>
    by_cases eq : p.1%w = t%w
    · cases e : prior t w p <;> cases g : hit t w p <;>
        simp [e,g,excludes,label,eq] at ih ⊢ <;> exact ih
    · rw [filter_cons,filter_cons,agree_one t w p eq]
      split <;> simp only [map_cons,filter_cons,ih]

theorem shared_cut
    (old : Fits h w (tiles.filter (prior t w)) l s)
    (new : Fits h w (tiles.filter (hit t w)) q r) :
    kept h w (t%w) l s = kept h w (t%w) q r := by
  rw [survivors,survivors,old,new,agree]

theorem prior_succ (t w : ℕ) : prior (t+1) w = hit t w := by
  funext p
  simp [prior,hit,Nat.lt_succ_iff,Nat.succ_le_iff]

theorem initial (tiles : Origins) (h w : ℕ) :
    Fits h w (tiles.filter (prior 0 w)) 0 [] := by
  have emp : tiles.filter (prior 0 w) = [] := by
    apply filter_eq_nil_iff.mpr
    simp [prior]
  rw [emp]
  rfl

def origin (t w : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (t - (t-p.2)%w,p.1)

theorem locate_start (beginning : x ≤ t) (inside : t < x+w) :
    t - (t-x%w)%w = x := by
  have d := Nat.mod_add_div x w
  have sub : t - x%w = t-x + w*(x/w) := by omega
  rw [sub,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show t-x < w by omega)]
  omega

theorem origins_on_line (tiles : Origins) (w t : ℕ) :
    (signal w (tiles.filter (hit t w))).map (origin t w) = tiles.filter (hit t w) := by
  unfold signal
  rw [map_map]
  refine Eq.trans ?_ (map_id (tiles.filter (hit t w)))
  apply map_congr_left
  intro p hp
  obtain ⟨-,h⟩ := mem_filter.mp hp
  obtain ⟨b,e⟩ := of_decide_eq_true h
  exact Prod.ext (locate_start b e) rfl

end PalletLoading.Marked
