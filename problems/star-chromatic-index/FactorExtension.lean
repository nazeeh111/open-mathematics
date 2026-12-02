import Std

namespace FactorExtension
abbrev Edge := Nat × Nat

def touches (es : Array Edge) (e v : Nat) : Prop :=
  (es[e]?.map Prod.fst = some v) ∨ (es[e]?.map Prod.snd = some v)

def joins (es : Array Edge) (e u v : Nat) : Prop :=
  es[e]? = some (u,v) ∨ es[e]? = some (v,u)

structure Star (es : Array Edge) (c : Nat → Nat) : Prop where
  proper : ∀ e f v, e ≠ f → touches es e v → touches es f v → c e ≠ c f
  window : ∀ u v w x y a b d e : Nat,
    [u,v,w,x].Nodup → (y = u ∨ y ∉ [u,v,w,x]) →
    joins es a u v → joins es b v w → joins es d w x → joins es e x y →
    c a ≠ c d ∨ c b ≠ c e

private theorem collision : ∀ a b c d e : Fin 4,
    (a == b || a == c || a == d || a == e || b == c || b == d || b == e ||
     c == d || c == e || d == e) = true := by decide

private theorem noFive : ∀ a b c d e : Fin 4,
  a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
  c ≠ d → c ≠ e → d ≠ e → False := by
  intro a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h := collision a b c d e
  simp_all

private def down (x : Fin (k+4)) (_ : k ≤ x.val) : Fin 4 :=
  ⟨x.val-k, by have := x.isLt; omega⟩

private theorem separate (x y : Fin (k+4)) (hx : k ≤ x.val) (hy : k ≤ y.val)
    (hn : x.val ≠ y.val) : down x hx ≠ down y hy := by
  intro eq
  have he := congrArg Fin.val eq
  change x.val-k = y.val-k at he
  omega

namespace Three
def es : Array Edge := #[(0,2), (1,4), (0,6), (1,8), (3,5), (2,7), (3,9), (4,6), (5,8), (7,9), (0,1), (2,3), (4,5), (6,7), (8,9)]
def fixed : Array Nat := #[0, 0, 1, 1, 0, 1, 1, 2, 2, 2]
def color (f : Nat → Fin 7) (e : Nat) : Nat :=
  if e < 10 then fixed[e]! else (f (e-10)).val
private theorem floorBound (z : Nat) (h0 : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ 2) : 3 ≤ z := by omega
theorem lower (f : Nat → Fin 7) : ¬ Star es (color f) := by
  intro h
  have old0_0 : (f 0).val ≠ 0 := by
    intro eq
    have t := h.proper 0 10 0 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 0 ≠ (f 0).val at t
    simp [eq] at t
  have old1_0 : (f 1).val ≠ 0 := by
    intro eq
    have t := h.proper 0 11 2 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 0 ≠ (f 1).val at t
    simp [eq] at t
  have old2_0 : (f 2).val ≠ 0 := by
    intro eq
    have t := h.proper 1 12 4 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 0 ≠ (f 2).val at t
    simp [eq] at t
  have old0_1 : (f 0).val ≠ 1 := by
    intro eq
    have t := h.proper 2 10 0 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 1 ≠ (f 0).val at t
    simp [eq] at t
  have old3_1 : (f 3).val ≠ 1 := by
    intro eq
    have t := h.proper 2 13 6 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 1 ≠ (f 3).val at t
    simp [eq] at t
  have old4_1 : (f 4).val ≠ 1 := by
    intro eq
    have t := h.proper 3 14 8 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 1 ≠ (f 4).val at t
    simp [eq] at t
  have old1_1 : (f 1).val ≠ 1 := by
    intro eq
    have t := h.proper 5 11 2 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 1 ≠ (f 1).val at t
    simp [eq] at t
  have old2_2 : (f 2).val ≠ 2 := by
    intro eq
    have t := h.proper 7 12 4 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 2 ≠ (f 2).val at t
    simp [eq] at t
  have old3_2 : (f 3).val ≠ 2 := by
    intro eq
    have t := h.proper 7 13 6 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 2 ≠ (f 3).val at t
    simp [eq] at t
  have old4_2 : (f 4).val ≠ 2 := by
    intro eq
    have t := h.proper 8 14 8 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 2 ≠ (f 4).val at t
    simp [eq] at t
  have old3_0 : (f 3).val ≠ 0 := by
    intro eq
    have t := h.window 0 2 7 6 0 0 5 13 2 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ (f 3).val ∨ 1 ≠ 1 at t
    simp [eq] at t
  have old1_2 : (f 1).val ≠ 2 := by
    intro eq
    have t := h.window 0 2 3 5 8 0 11 4 8 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ (f 1).val ≠ 2 at t
    simp [eq] at t
  have diff1_2 : (f 1).val ≠ (f 2).val := by
    intro eq
    have t := h.window 0 2 3 5 4 0 11 4 12 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ (f 1).val ≠ (f 2).val at t
    simp [eq] at t
  have old2_1 : (f 2).val ≠ 1 := by
    intro eq
    have t := h.window 0 6 4 5 8 2 7 12 8 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 1 ≠ (f 2).val ∨ 2 ≠ 2 at t
    simp [eq] at t
  have diff1_3 : (f 1).val ≠ (f 3).val := by
    intro eq
    have t := h.window 0 6 7 2 3 2 13 5 11 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 1 ≠ 1 ∨ (f 3).val ≠ (f 1).val at t
    simp [eq] at t
  have diff0_2 : (f 0).val ≠ (f 2).val := by
    intro eq
    have t := h.window 0 1 4 5 3 10 1 12 4 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 2).val ∨ 0 ≠ 0 at t
    simp [eq] at t
  have diff0_4 : (f 0).val ≠ (f 4).val := by
    intro eq
    have t := h.window 0 1 8 9 3 10 3 14 6 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 4).val ∨ 1 ≠ 1 at t
    simp [eq] at t
  have old4_0 : (f 4).val ≠ 0 := by
    intro eq
    have t := h.window 1 8 9 3 5 3 14 6 4 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 1 ≠ 1 ∨ (f 4).val ≠ 0 at t
    simp [eq] at t
  have diff1_4 : (f 1).val ≠ (f 4).val := by
    intro eq
    have t := h.window 1 8 9 3 2 3 14 6 11 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 1 ≠ 1 ∨ (f 4).val ≠ (f 1).val at t
    simp [eq] at t
  have diff0_1 : (f 0).val ≠ (f 1).val := by
    intro eq
    have t := h.window 1 0 2 3 5 10 0 11 4 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 1).val ∨ 0 ≠ 0 at t
    simp [eq] at t
  have diff0_3 : (f 0).val ≠ (f 3).val := by
    intro eq
    have t := h.window 1 0 6 7 2 10 2 13 5 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 3).val ∨ 1 ≠ 1 at t
    simp [eq] at t
  have old0_2 : (f 0).val ≠ 2 := by
    intro eq
    have t := h.window 2 0 1 4 6 0 10 1 7 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ (f 0).val ≠ 2 at t
    simp [eq] at t
  have diff3_4 : (f 3).val ≠ (f 4).val := by
    intro eq
    have t := h.window 4 6 7 9 8 7 13 9 14 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 2 ≠ 2 ∨ (f 3).val ≠ (f 4).val at t
    simp [eq] at t
  have diff2_4 : (f 2).val ≠ (f 4).val := by
    intro eq
    have t := h.window 4 5 8 9 7 12 8 14 9 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 2).val ≠ (f 4).val ∨ 2 ≠ 2 at t
    simp [eq] at t
  have diff2_3 : (f 2).val ≠ (f 3).val := by
    intro eq
    have t := h.window 5 4 6 7 9 12 7 13 9 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 2).val ≠ (f 3).val ∨ 2 ≠ 2 at t
    simp [eq] at t
  have lo0 := floorBound (f 0).val old0_0 old0_1 old0_2
  have lo1 := floorBound (f 1).val old1_0 old1_1 old1_2
  have lo2 := floorBound (f 2).val old2_0 old2_1 old2_2
  have lo3 := floorBound (f 3).val old3_0 old3_1 old3_2
  have lo4 := floorBound (f 4).val old4_0 old4_1 old4_2
  apply noFive (down (f 0) lo0) (down (f 1) lo1) (down (f 2) lo2) (down (f 3) lo3) (down (f 4) lo4)
  · exact separate _ _ _ _ diff0_1
  · exact separate _ _ _ _ diff0_2
  · exact separate _ _ _ _ diff0_3
  · exact separate _ _ _ _ diff0_4
  · exact separate _ _ _ _ diff1_2
  · exact separate _ _ _ _ diff1_3
  · exact separate _ _ _ _ diff1_4
  · exact separate _ _ _ _ diff2_3
  · exact separate _ _ _ _ diff2_4
  · exact separate _ _ _ _ diff3_4
#print axioms lower
end Three
namespace Four
def es : Array Edge := #[(0,1), (1,2), (2,3), (3,4), (4,0), (5,7), (6,8), (7,9), (8,5), (9,6), (0,5), (1,6), (2,7), (3,8), (4,9)]
def fixed : Array Nat := #[0, 1, 0, 2, 3, 0, 0, 1, 2, 3]
def color (f : Nat → Fin 8) (e : Nat) : Nat :=
  if e < 10 then fixed[e]! else (f (e-10)).val
private theorem floorBound (z : Nat) (h0 : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ 2) (h3 : z ≠ 3) : 4 ≤ z := by omega
theorem lower (f : Nat → Fin 8) : ¬ Star es (color f) := by
  intro h
  have old0_0 : (f 0).val ≠ 0 := by
    intro eq
    have t := h.proper 0 10 0 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 0 ≠ (f 0).val at t
    simp [eq] at t
  have old1_0 : (f 1).val ≠ 0 := by
    intro eq
    have t := h.proper 0 11 1 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 0 ≠ (f 1).val at t
    simp [eq] at t
  have old1_1 : (f 1).val ≠ 1 := by
    intro eq
    have t := h.proper 1 11 1 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 1 ≠ (f 1).val at t
    simp [eq] at t
  have old2_1 : (f 2).val ≠ 1 := by
    intro eq
    have t := h.proper 1 12 2 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 1 ≠ (f 2).val at t
    simp [eq] at t
  have old2_0 : (f 2).val ≠ 0 := by
    intro eq
    have t := h.proper 2 12 2 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 0 ≠ (f 2).val at t
    simp [eq] at t
  have old3_0 : (f 3).val ≠ 0 := by
    intro eq
    have t := h.proper 2 13 3 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 0 ≠ (f 3).val at t
    simp [eq] at t
  have old3_2 : (f 3).val ≠ 2 := by
    intro eq
    have t := h.proper 3 13 3 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 2 ≠ (f 3).val at t
    simp [eq] at t
  have old4_2 : (f 4).val ≠ 2 := by
    intro eq
    have t := h.proper 3 14 4 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 2 ≠ (f 4).val at t
    simp [eq] at t
  have old0_3 : (f 0).val ≠ 3 := by
    intro eq
    have t := h.proper 4 10 0 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 3 ≠ (f 0).val at t
    simp [eq] at t
  have old4_3 : (f 4).val ≠ 3 := by
    intro eq
    have t := h.proper 4 14 4 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 3 ≠ (f 4).val at t
    simp [eq] at t
  have old4_1 : (f 4).val ≠ 1 := by
    intro eq
    have t := h.proper 7 14 9 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 1 ≠ (f 4).val at t
    simp [eq] at t
  have old0_2 : (f 0).val ≠ 2 := by
    intro eq
    have t := h.proper 8 10 5 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 2 ≠ (f 0).val at t
    simp [eq] at t
  have old1_3 : (f 1).val ≠ 3 := by
    intro eq
    have t := h.proper 9 11 6 (by decide) (by unfold touches; decide) (by unfold touches; decide)
    change 3 ≠ (f 1).val at t
    simp [eq] at t
  have old3_1 : (f 3).val ≠ 1 := by
    intro eq
    have t := h.window 0 1 2 3 8 0 1 2 13 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ 1 ≠ (f 3).val at t
    simp [eq] at t
  have old1_2 : (f 1).val ≠ 2 := by
    intro eq
    have t := h.window 0 1 6 8 5 0 11 6 8 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ (f 1).val ≠ 2 at t
    simp [eq] at t
  have diff1_3 : (f 1).val ≠ (f 3).val := by
    intro eq
    have t := h.window 0 1 6 8 3 0 11 6 13 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ (f 1).val ≠ (f 3).val at t
    simp [eq] at t
  have old3_3 : (f 3).val ≠ 3 := by
    intro eq
    have t := h.window 0 4 3 8 5 4 3 13 8 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 3 ≠ (f 3).val ∨ 2 ≠ 2 at t
    simp [eq] at t
  have old4_0 : (f 4).val ≠ 0 := by
    intro eq
    have t := h.window 0 4 9 6 8 4 14 9 6 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 3 ≠ 3 ∨ (f 4).val ≠ 0 at t
    simp [eq] at t
  have diff1_4 : (f 1).val ≠ (f 4).val := by
    intro eq
    have t := h.window 0 4 9 6 1 4 14 9 11 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 3 ≠ 3 ∨ (f 4).val ≠ (f 1).val at t
    simp [eq] at t
  have diff0_2 : (f 0).val ≠ (f 2).val := by
    intro eq
    have t := h.window 0 5 7 2 3 10 5 12 2 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 2).val ∨ 0 ≠ 0 at t
    simp [eq] at t
  have diff0_3 : (f 0).val ≠ (f 3).val := by
    intro eq
    have t := h.window 0 5 8 3 4 10 8 13 3 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 3).val ∨ 2 ≠ 2 at t
    simp [eq] at t
  have old0_1 : (f 0).val ≠ 1 := by
    intro eq
    have t := h.window 1 0 5 7 9 0 10 5 7 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ (f 0).val ≠ 1 at t
    simp [eq] at t
  have old2_3 : (f 2).val ≠ 3 := by
    intro eq
    have t := h.window 1 2 7 9 6 1 12 7 9 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 1 ≠ 1 ∨ (f 2).val ≠ 3 at t
    simp [eq] at t
  have diff2_4 : (f 2).val ≠ (f 4).val := by
    intro eq
    have t := h.window 1 2 7 9 4 1 12 7 14 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 1 ≠ 1 ∨ (f 2).val ≠ (f 4).val at t
    simp [eq] at t
  have old2_2 : (f 2).val ≠ 2 := by
    intro eq
    have t := h.window 2 7 5 8 6 12 5 8 6 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 2).val ≠ 2 ∨ 0 ≠ 0 at t
    simp [eq] at t
  have diff2_3 : (f 2).val ≠ (f 3).val := by
    intro eq
    have t := h.window 5 7 2 3 8 5 12 2 13 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 0 ≠ 0 ∨ (f 2).val ≠ (f 3).val at t
    simp [eq] at t
  have diff3_4 : (f 3).val ≠ (f 4).val := by
    intro eq
    have t := h.window 5 8 3 4 9 8 13 3 14 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change 2 ≠ 2 ∨ (f 3).val ≠ (f 4).val at t
    simp [eq] at t
  have diff0_1 : (f 0).val ≠ (f 1).val := by
    intro eq
    have t := h.window 5 0 1 6 8 10 0 11 6 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 1).val ∨ 0 ≠ 0 at t
    simp [eq] at t
  have diff0_4 : (f 0).val ≠ (f 4).val := by
    intro eq
    have t := h.window 5 0 4 9 6 10 4 14 9 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 0).val ≠ (f 4).val ∨ 3 ≠ 3 at t
    simp [eq] at t
  have diff1_2 : (f 1).val ≠ (f 2).val := by
    intro eq
    have t := h.window 6 1 2 7 9 11 1 12 7 (by decide) (by decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide) (by unfold joins; decide)
    change (f 1).val ≠ (f 2).val ∨ 1 ≠ 1 at t
    simp [eq] at t
  have lo0 := floorBound (f 0).val old0_0 old0_1 old0_2 old0_3
  have lo1 := floorBound (f 1).val old1_0 old1_1 old1_2 old1_3
  have lo2 := floorBound (f 2).val old2_0 old2_1 old2_2 old2_3
  have lo3 := floorBound (f 3).val old3_0 old3_1 old3_2 old3_3
  have lo4 := floorBound (f 4).val old4_0 old4_1 old4_2 old4_3
  apply noFive (down (f 0) lo0) (down (f 1) lo1) (down (f 2) lo2) (down (f 3) lo3) (down (f 4) lo4)
  · exact separate _ _ _ _ diff0_1
  · exact separate _ _ _ _ diff0_2
  · exact separate _ _ _ _ diff0_3
  · exact separate _ _ _ _ diff0_4
  · exact separate _ _ _ _ diff1_2
  · exact separate _ _ _ _ diff1_3
  · exact separate _ _ _ _ diff1_4
  · exact separate _ _ _ _ diff2_3
  · exact separate _ _ _ _ diff2_4
  · exact separate _ _ _ _ diff3_4
#print axioms lower
end Four
end FactorExtension
