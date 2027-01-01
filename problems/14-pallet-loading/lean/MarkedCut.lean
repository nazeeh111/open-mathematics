import MarkedProfiles

/-! The transition rule of Marked lines, section 3.
Both endpoints may move. Each vacancy uses a rank in the old projection,
even if it lies in the interior of an old tile. The only required
compatibility is equality of the ordered crossing tiles, with positions. -/
namespace PalletLoading.Marked
open List

abbrev Slots := List (ℕ × ℕ)

def reach (h w l : ℕ) (s : Pieces) := l + height h w s

def impulses (h w l : ℕ) (s : Pieces) (l' : ℕ) (t : Pieces) : Changes :=
  edits (word s).length ((l:ℤ)-l') ((reach h w l' t:ℤ)-reach h w l s)
    (vacancyRanks h w l s l s) (vacancyRanks h w l s l' t)

def expanded (h w c : ℕ) (inv : ℤ) (l : ℕ) (s : Pieces) (l' : ℕ) (t : Pieces) :=
  augment w c inv (impulses h w l s l' t) (word s)

variable {h w c l l' y j : ℕ} {s t : Pieces} {inv : ℤ}

theorem length_change (h w l : ℕ) (s : Pieces) (l' : ℕ) (t : Pieces) :
    total (impulses h w l s l' t) (word s).length =
      (h:ℤ)*(((word t).length:ℤ)-(word s).length) + (w:ℤ)*((others t:ℤ)-others s) := by
  unfold impulses
  rw [edits_total (ranks_ok _ _ _ _ _ _) (ranks_ok _ _ _ _ _ _)]
  simp only [vacancyRanks,length_map,reach,height_count h w l s,height_count h w l' t]
  push_cast
  ring

theorem empty_cut (pw : 0 < w) (hinv : (h:ℤ)*inv ≡ 1 [ZMOD (w:ℤ)])
    (old : kept h w c l s = []) (new : kept h w c l' t = []) :
    PhaseEquivalent w (expanded h w c inv l s l' t) (word t) := by
  unfold expanded
  rw [homogeneous old,homogeneous new]
  exact gap pw hinv c ⟨_,length_change _ _ _ _ _ _⟩

private theorem split_expanded {a b d e : Pieces} (ph : 0 < h) (pw : 0 < w)
    (c j : ℕ) (inv : ℤ)
    (old : l + height h w a = y) (new : l' + height h w d = y) :
    expanded h w c inv l (a ++ .tile j::b) l' (d ++ .tile j::e) =
    expanded h w c inv l a l' d ++ j :: expanded h w c inv (y+h) b (y+h) e := by
  have el : reach h w l (a ++ .tile j::b) = reach h w (y+h) b := by
    simp only [reach,height_append,height_cons,Piece.span]
    omega
  have er : reach h w l' (d ++ .tile j::e) = reach h w (y+h) e := by
    simp only [reach,height_append,height_cons,Piece.span]
    omega
  have mid : (reach h w l' d:ℤ) - reach h w l a = 0 := by
    unfold reach
    rw [old,new,sub_self]
  unfold expanded impulses
  rw [el,er,mid,sub_self,word_append,word_tile,ranks_split ph pw j old old,
    ranks_split ph pw j old new]
  exact split_insert w c j inv _ _ _ _ (ranks_ok _ _ _ _ _ _) (ranks_ok _ _ _ _ _ _)

/-- Retained letters are matched across the cut in increasing starting
coordinate. All other pieces are allowed to change. -/
theorem persistent {pairs : Slots} (ph : 0 < h) (pw : 0 < w)
    (hinv : (h:ℤ)*inv ≡ 1 [ZMOD (w:ℤ)])
    (old : kept h w c l s = pairs) (new : kept h w c l' t = pairs) :
    PhaseEquivalent w (expanded h w c inv l s l' t) (word t) := by
  induction pairs generalizing l l' s t with
  | nil => exact empty_cut pw hinv old new
  | cons p ps ih =>
    rcases p with ⟨y,j⟩
    obtain ⟨a,b,rfl,ha,hla,hb⟩ := split_first old
    obtain ⟨d,e,rfl,hd,hld,he⟩ := split_first new
    rw [split_expanded ph pw c j inv hla hld,word_append,word_tile]
    apply append_eq (empty_cut pw hinv ha hd)
    exact append_eq (PhaseEquivalent.refl [j]) (ih hb he)

/-- `before` and `after` are the ranks of the old and new vacancies.
This is the executable update. Its input contains no list of gaps. -/
def advance (w c : ℕ) (inv : ℤ) (base : Word) (left right : ℤ)
    (before after : List ℕ) : Word :=
  normal w (augment w c inv (edits base.length left right before after) base)

/-- When neither line has a vacancy, reducing the old projection before
updating is exact, including simultaneous endpoint changes at rank zero. -/
theorem advance_clean {u : Word} (pw : 0 < w) (vu : Valid w u)
    (c : ℕ) (inv a b : ℤ) :
    advance w c inv (normal w u) a b [] [] = advance w c inv u a b [] [] := by
  unfold advance
  apply normal_eq pw
  exact (clean pw c inv a b _).trans
    ((beside (normal_equiv pw vu) _ _).trans (clean pw c inv a b _).symm)

def baseFor (w : ℕ) (before after : List ℕ) (u : Word) : Word :=
  if before = [] ∧ after = [] then normal w u else u

theorem transition (ph : 0 < h) (pw : 0 < w)
    (hinv : (h:ℤ)*inv ≡ 1 [ZMOD (w:ℤ)]) (vu : Valid w (word s))
    (shared : kept h w c l s = kept h w c l' t) :
    let before := vacancyRanks h w l s l s
    let after := vacancyRanks h w l s l' t
    advance w c inv (baseFor w before after (word s))
      ((l:ℤ)-l') ((reach h w l' t:ℤ)-reach h w l s) before after =
      normal w (word t) := by
  have raw : advance w c inv (word s) ((l:ℤ)-l') ((reach h w l' t:ℤ)-reach h w l s)
      (vacancyRanks h w l s l s) (vacancyRanks h w l s l' t) = normal w (word t) :=
    normal_eq pw (persistent ph pw hinv shared rfl)
  dsimp only [baseFor]
  split
  next yes =>
    rw [yes.1,yes.2] at raw ⊢
    exact (advance_clean pw vu _ _ _ _).trans raw
  next => exact raw

/-- Coprimality supplies the inverse via Bézout's identity. -/
theorem transition_of_coprime (ph : 0 < h) (pw : 0 < w)
    (cop : h.Coprime w) (vu : Valid w (word s))
    (shared : kept h w c l s = kept h w c l' t) :
    let before := vacancyRanks h w l s l s
    let after := vacancyRanks h w l s l' t
    advance w c (Nat.gcdA h w) (baseFor w before after (word s))
      ((l:ℤ)-l') ((reach h w l' t:ℤ)-reach h w l s) before after =
      normal w (word t) :=
  transition ph pw (gcd_inverse cop) vu shared

end PalletLoading.Marked
