import Ground
import Marks

namespace Seven
open Tint
set_option maxHeartbeats 1600000

theorem base_compatible (x y : Nat) (h : Near x y) :
    Match (pal.base x) (pal.base y) := by
  have dis : pal.nh &&& pal.ad = 0 := by decide +kernel
  rw [palette.1] at dis
  by_cases hx : x < P
  · by_cases hy : y < P
    · unfold Palette.base
      rw [ite_eq_left hx, ite_eq_left hy]
      by_cases nx : pal.n.testBit x
      · rw [ite_eq_left nx]
        by_cases ny : pal.n.testBit y
        · rw [ite_eq_left ny]
          exact Or.inr (Or.inr rfl)
        · rw [ite_eq_right ny]
          by_cases ay : pal.ad.testBit y
          · exact False.elim (disjoint dis (contact hx hy nx h) ay)
          · rw [ite_eq_right ay]
            exact Or.inr (Or.inl rfl)
      · rw [ite_eq_right nx]
        by_cases ax : pal.ad.testBit x
        · rw [ite_eq_left ax]
          by_cases ny : pal.n.testBit y
          · exact False.elim (disjoint dis (contact hy hx ny (near_sym h)) ax)
          · rw [ite_eq_right ny]
            split <;> simp [Match]
        · rw [ite_eq_right ax]
          exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [Palette.base,hy]))
  · exact Or.inl (by simp [Palette.base,hx])

theorem opposite_marks {m n : Nat} {a : Piece pal m} {b : Piece pal n}
    (ha : Mark a e) (hb : Mark b o) : Sep a b := by
  intro x hx y hy meet
  have ex := (ha.resolve_left (by decide)) x hx
  have oy := (hb.resolve_left (by decide)) y hy
  have eq := match_words base_compatible meet
  simp [Match,ex,oy] at eq

end Seven
