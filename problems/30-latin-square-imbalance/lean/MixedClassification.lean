import MixedSmall
import CoverFamily

/-! Classification on genuine Latin squares. The permitted row ordering
is shared by all symbols. Every symbol can use its own shifted Williams
profile with either orientation of the ranks, a nonzero multiplier, and
optional inversion. -/

namespace Balance.Mixed
variable {n : ℕ}

def reindex (P : Layout n) (e : Equiv.Perm (Fin n)) : Layout n where
  pos i := P.pos (e i)
  col s := (P.col s).comp e.bijective

def Fits (hp : (n+1).Prime) (P : Layout n) : Prop :=
  ∃ e, Family hp (reindex P e)

theorem family_necessary (hp : (n+1).Prime) (hm : n % 6 = 4)
    (P : Layout n) (h : Family hp P) (w : P.window) : n = 4 ∨ n = 10 := by
  by_cases hbig : 28 < n
  · exact (large h hm hbig w).elim
  have poss : n = 4 ∨ n = 10 ∨ n = 16 ∨ n = 22 ∨ n = 28 := by omega
  rcases poss with h4|h10|h16|h22|h28
  · exact .inl h4
  · exact .inr h10
  · subst n
    exact (Cover.sound P (Cover.from_family h) Cover.masks_ok Cover.exclusion w).elim
  · subst n
    exact (no23 h w).elim
  · subst n
    exact (no29 h w).elim

lemma to_square (hp : (n+1).Prime) (hm : n % 6 = 4)
    (P : Layout n) (h : Family hp P) (w : P.window) :
    ∃ (L : Fin n → Fin n → Fin n) (latin : IsLatin L),
      Fits hp (layoutOf latin) ∧ (layoutOf latin).imbalance = 4*(n:ℚ)*(n-1)/9 := by
  refine ⟨P.square,P.latin,⟨Equiv.refl _,?_⟩,
    ((layoutOf P.latin).equality (by omega)).mpr ?_⟩
  · simpa only [Family,reindex,positions,Equiv.refl_apply,Layout.recover] using h
  · simpa only [Layout.window,Layout.D,Layout.recover] using w

theorem classification (hp : (n+1).Prime) (hm : n % 6 = 4) :
    (∃ (L : Fin n → Fin n → Fin n) (latin : IsLatin L),
      Fits hp (layoutOf latin) ∧ (layoutOf latin).imbalance = 4*(n:ℚ)*(n-1)/9)
        ↔ n = 4 ∨ n = 10 := by
  constructor
  · rintro ⟨L,latin,⟨e,h⟩,hi⟩
    have w := ((layoutOf latin).equality (by omega)).mp hi
    apply family_necessary hp hm _ h
    exact fun i j ne => w (e i) (e j) (e.injective.ne ne)
  · rintro (h4|h10)
    · subst n
      exact to_square hp hm _ (regular hp (b := 1) (by decide)) (four hp)
    · subst n
      exact to_square hp hm _ (regular hp (b := 2) (by decide)) (ten hp)

end Balance.Mixed
