import Descent136

namespace PeriodEight136
open SignParity Golay Central136 Descent136

private def byteFits (h s : Nat) := (List.range 136).all fun i =>
  s.testBit i == h.testBit (i%8)

private def bad : List (Nat × Nat × List Nat) := [
  (0x17,0x1717171717171717171717171717171717,[2, 68]),
  (0xe8,0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8,[2, 68]),
  (0x2b,0x2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b,[2, 68]),
  (0xd4,0xd4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4,[2, 68]),
  (0x4d,0x4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d4d,[10, 68, 126]),
  (0xb2,0xb2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2b2,[10, 68, 126]),
  (0x69,0x6969696969696969696969696969696969,[2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 70]),
  (0x96,0x9696969696969696969696969696969696,[2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 70]),
  (0x71,0x7171717171717171717171717171717171,[62, 68, 74]),
  (0x8e,0x8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e,[62, 68, 74])
]

private def badCheck : Nat × Nat × List Nat → Bool := fun (h,s,ks) =>
  byteFits h s && certified 136 s s ks
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem badOK : bad.all badCheck=true := by decide +kernel

private def regular : List (Nat × Nat × Nat) :=
  [(0x0f,4,0),(0xf0,4,4),(0x33,2,0),(0xcc,2,2),(0x55,1,0),(0xaa,1,1)]
private def regCheck : Nat × Nat × Nat → Bool := fun (h,r,o) =>
  decide ((r,o) ∈ params) && byteFits h (mask r o)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem regOK : regular.all regCheck=true := by decide +kernel

private def mirrorByte (h : Nat) := (List.range 8).all fun i =>
  h.testBit i != h.testBit (7-i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem catalogue : ∀ h : Fin 256, mirrorByte h.val=true →
    h.val ∈ bad.map Prod.fst ∨ h.val ∈ regular.map Prod.fst := by decide +kernel

/-- The true agreement selector of period eight forces an ordinary binary
Golay pair at half the length. All byte patterns are covered. -/
theorem periodic_descends (h : Fin 256) (x y : Row)
    (hx : binary 136 x) (hy : binary 136 y) (hc : complementary 136 x y)
    (periodic : ∀ i, i<136 → h.val.testBit (i%8)=decide (x i=y i)) :
    ∃ a b, binary 68 a ∧ binary 68 b ∧ complementary 68 a b := by
  have mirror : mirrorByte h.val=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have bound := List.mem_range.mp hi
    have a := periodic i (by omega)
    have b := periodic (135-i) (by omega)
    rw [Nat.mod_eq_of_lt bound] at a
    rw [show (135-i)%8=7-i by omega] at b
    have z := mirror_agreement 136 (by decide) x y hx hy hc i (by omega)
    change (x i = y i ↔ x (135-i) ≠ y (135-i)) at z
    by_cases eq : x i=y i <;> simp_all [mirrorByte]
  rcases catalogue h mirror with hb | hr
  · obtain ⟨⟨h',s,ks⟩,mem,eq⟩ := List.mem_map.mp hb
    change h'=h.val at eq
    subst h'
    have good := List.all_eq_true.mp badOK _ mem
    change (byteFits h.val s && certified 136 s s ks)=true at good
    obtain ⟨hm,hs⟩ := Bool.and_eq_true _ _ |>.mp good
    have how (i : Nat) (hi : i<136) : s.testBit i = decide (x i=y i) := by
      have he := List.all_eq_true.mp hm i (List.mem_range.mpr hi)
      exact (eq_of_beq he).trans (periodic i hi)
    exact False.elim (no_single 136 (by decide) s ks hs x y hx hy how hc)
  · obtain ⟨⟨h',r,o⟩,mem,eq⟩ := List.mem_map.mp hr
    change h'=h.val at eq
    subst h'
    have good := List.all_eq_true.mp regOK _ mem
    change (decide ((r,o)∈params) && byteFits h.val (mask r o))=true at good
    obtain ⟨hr,hm⟩ := Bool.and_eq_true _ _ |>.mp good
    apply regular_descends r o (of_decide_eq_true hr) x y hx hy hc
    intro i hi
    have he := List.all_eq_true.mp hm i (List.mem_range.mpr hi)
    exact (eq_of_beq he).trans (periodic i hi)

#print axioms periodic_descends
end PeriodEight136
