import MarkedTransition

/-! A scan line is a finite ordered list of tiles and vacancies.
We work with one projection at a time. `tile j` is a tile occupying h
positions at phase j. A tile of the opposite orientation occupies w
positions. Its phase plays no role in this projection.
The first available position is arbitrary, and the line may be empty. -/

namespace PalletLoading.Marked
open List

inductive Piece where
  | tile (j : ℕ)
  | other
  | empty
  deriving DecidableEq, Repr

abbrev Pieces := List Piece

def Piece.phase : Piece → Option ℕ
  | tile j => some j
  | _ => none

def Piece.keep (c : ℕ) : Piece → Option ℕ
  | tile j => if j = c then none else some j
  | _ => none

def Piece.vacant : Piece → Option ℕ
  | empty => some 0
  | _ => none

def Piece.span (h w : ℕ) : Piece → ℕ
  | tile _ => h
  | other => w
  | empty => 1

def height (h w : ℕ) (s : Pieces) := (s.map (Piece.span h w)).sum

def word (s : Pieces) := s.filterMap Piece.phase

def others (s : Pieces) := (s.filter (· == .other)).length

/-- Return the absolute starting coordinates of the selected pieces,
each paired with its label. -/
def locate (h w : ℕ) (f : Piece → Option ℕ) (l : ℕ) : Pieces → List (ℕ × ℕ)
  | [] => []
  | x::s =>
    let t := locate h w f (l + x.span h w) s
    match f x with
    | none => t
    | some j => (l,j)::t

def starts (h w l : ℕ) (s : Pieces) :=
  (locate h w Piece.phase l s).map Prod.fst

def holes (h w l : ℕ) (s : Pieces) :=
  (locate h w Piece.vacant l s).map Prod.fst

def kept (h w c l : ℕ) (s : Pieces) :=
  locate h w (Piece.keep c) l s

/-- Count starting coordinates strictly below y in the old projection. -/
def rank (positions : List ℕ) (y : ℕ) :=
  (positions.filter (· < y)).length

variable {h w c l l' y j : ℕ} {s t : Pieces} {f : Piece → Option ℕ}

@[simp] theorem height_nil (h w : ℕ) : height h w [] = 0 := rfl

@[simp] theorem height_cons (h w : ℕ) (x : Piece) (s : Pieces) :
    height h w (x::s) = x.span h w + height h w s := by simp [height]

@[simp] theorem height_append (h w : ℕ) (s t : Pieces) :
    height h w (s++t) = height h w s + height h w t := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih,add_assoc]

@[simp] theorem word_append (s t : Pieces) :
    word (s++t) = word s ++ word t := by simp [word]

@[simp] theorem word_tile (j : ℕ) (s : Pieces) :
    word (.tile j::s) = j :: word s := rfl

theorem locate_append (f : Piece → Option ℕ) (l : ℕ) (s t : Pieces) :
    locate h w f l (s++t) =
      locate h w f l s ++ locate h w f (l+height h w s) t := by
  induction s generalizing l with
  | nil => simp [locate]
  | cons x s ih =>
    cases eq : f x <;> simp [locate,eq,ih,add_assoc]

theorem loc_bounds (ph : 0 < h) (pw : 0 < w) {p : ℕ × ℕ}
    (mem : p ∈ locate h w f l s) :
    l ≤ p.1 ∧ p.1 < l + height h w s := by
  induction s generalizing l with
  | nil => simp [locate] at mem
  | cons x s ih =>
    have pos : 0 < x.span h w := by cases x <;> simp [Piece.span,ph,pw]
    rw [height_cons]
    cases eq : f x with
    | none =>
      have he := ih (l:=l+x.span h w) (by simpa [locate,eq] using mem)
      omega
    | some i =>
      simp only [locate,eq,mem_cons] at mem
      rcases mem with rfl|mem
      · simp only
        omega
      have he := ih mem
      omega

theorem coords_bounds (ph : 0 < h) (pw : 0 < w)
    (mem : y ∈ (locate h w f l s).map Prod.fst) :
    l ≤ y ∧ y < l + height h w s := by
  obtain ⟨p,hp,rfl⟩ := mem_map.mp mem
  exact loc_bounds ph pw hp

@[simp] theorem starts_length (h w l : ℕ) (s : Pieces) :
    (starts h w l s).length = (word s).length := by
  unfold starts word
  rw [length_map]
  induction s generalizing l with
  | nil => rfl
  | cons x s ih =>
    cases x <;> simp [locate,Piece.phase,ih]

theorem height_count (h w l : ℕ) (s : Pieces) :
    height h w s = h*(word s).length + w*(others s) + (holes h w l s).length := by
  unfold holes word others
  rw [length_map]
  induction s generalizing l with
  | nil => simp [locate]
  | cons x s ih =>
    rw [height_cons,ih (l+x.span h w)]
    cases x <;> simp [Piece.span,Piece.phase,Piece.vacant,locate,Nat.mul_succ] <;> omega

theorem homogeneous (no : kept h w c l s = []) :
    word s = replicate (word s).length c := by
  unfold kept at no
  induction s generalizing l with
  | nil => rfl
  | cons x s ih =>
    cases x with
    | tile j =>
      by_cases eq : j = c
      · subst j
        simp [locate,Piece.keep] at no
        rw [word_tile,length_cons,replicate_succ,← ih no]
      · simp [locate,Piece.keep,eq] at no
    | other | empty =>
      simp [locate,Piece.keep] at no
      exact ih no

/-- Split at the first retained tile in the projection. -/
theorem split_first {rest : List (ℕ × ℕ)}
    (eq : kept h w c l s = (y,j)::rest) :
    ∃ a b, s = a ++ Piece.tile j::b ∧ kept h w c l a = [] ∧
      l + height h w a = y ∧ kept h w c (y+h) b = rest := by
  unfold kept at *
  induction s generalizing l with
  | nil => contradiction
  | cons x s ih =>
    by_cases e : Piece.keep c x = none
    · simp [locate,e] at eq
      obtain ⟨a,b,ha,hb,hy,hr⟩ := ih eq
      exact ⟨x::a,b,by rw [cons_append,ha],by simp [locate,e,hb],
        by rw [height_cons]; omega,hr⟩
    · cases x with
      | tile i =>
        have ne : i ≠ c := by simpa [Piece.keep] using e
        simp [locate,Piece.keep,ne,Piece.span] at eq
        obtain ⟨⟨rfl,rfl⟩,hr⟩ := eq
        exact ⟨[],s,rfl,rfl,by simp,hr⟩
      | other | empty => simp [Piece.keep] at e


/-- The old tile starts locate vacancies on *either* line. -/
def vacancyRanks (h w l : ℕ) (s : Pieces) (q : ℕ) (t : Pieces) :=
  (holes h w q t).map (rank (starts h w l s))

theorem ranks_ok (h w l : ℕ) (s : Pieces) (q : ℕ) (t : Pieces) :
    Ranked (word s).length (vacancyRanks h w l s q t) := by
  intro r hr
  obtain ⟨y,_,rfl⟩ := mem_map.mp hr
  unfold rank
  exact (length_filter_le _ _).trans (starts_length _ _ _ _).le

private theorem rank_lower {a b : Word} (left : y < j) (right : ∀ x ∈ b, j ≤ x) :
    rank (a ++ j::b) y = rank a y := by
  have h : b.filter (· < y) = [] := by
    apply filter_eq_nil_iff.mpr
    intro x hm
    have := right x hm
    simp
    omega
  unfold rank
  simp [filter_append,h,show ¬ j < y by omega]

private theorem rank_upper {a b : Word} (right : j < y) (left : ∀ x ∈ a, x ≤ j) :
    rank (a ++ j::b) y = a.length + 1 + rank b y := by
  have h : a.filter (· < y) = a := by
    apply filter_eq_self.mpr
    intro x hm
    have := left x hm
    simp
    omega
  unfold rank
  simp [filter_append,h,right]
  omega

theorem starts_split (h w l j : ℕ) (a b : Pieces) (e : l + height h w a = y) :
    starts h w l (a ++ .tile j::b) =
    starts h w l a ++ y :: starts h w (y+h) b := by
  simp [starts,locate_append,locate,e,Piece.phase,Piece.span]

theorem holes_split (h w l j : ℕ) (a b : Pieces) (e : l + height h w a = y) :
    holes h w l (a ++ .tile j::b) = holes h w l a ++ holes h w (y+h) b := by
  simp [holes,locate_append,locate,e,Piece.vacant,Piece.span]

/-- All earlier vacancies have rank at most the number of projected
letters before the persistent tile. All later ranks shift by that number
plus one. A vacancy may be strictly inside a departing tile. -/
theorem ranks_split {a b d e : Pieces} (ph : 0 < h) (pw : 0 < w) (j : ℕ)
    (old : l + height h w a = y) (face : l' + height h w d = y) :
    vacancyRanks h w l (a ++ .tile j::b) l' (d ++ .tile j::e) =
    fields (word a).length (vacancyRanks h w l a l' d)
      (vacancyRanks h w (y+h) b (y+h) e) := by
  unfold vacancyRanks fields
  rw [starts_split _ _ _ _ _ _ old, holes_split _ _ _ _ _ _ face,map_append,map_map]
  congr 1
  · apply map_congr_left
    intro y' hy'
    have hr := (coords_bounds ph pw hy').2
    apply rank_lower (by omega)
    intro x hx
    have lo := (coords_bounds ph pw hx).1
    omega
  · apply map_congr_left
    intro y' hy'
    have hr := (coords_bounds ph pw hy').1
    rw [rank_upper (by omega) (by
      intro x hx
      have hi := (coords_bounds ph pw hx).2
      omega),starts_length]
    rfl

end PalletLoading.Marked
