import BoxRows.Row0
import BoxRows.Row1
import BoxRows.Row2
import BoxRows.Row3
import BoxRows.Row4
import BoxRows.Row5
import BoxRows.Row6
import BoxRows.Row7
import BoxRows.Row8
import BoxRows.Row9
import BoxRows.Row10
import BoxRows.Row11
import BoxRows.Row12
import BoxRows.Row13
import BoxRows.Row14
import BoxRows.Row15
import BoxRows.Row16
import BoxCheck
import WeightDispatch
import Window17Acceptance
import Minimum

namespace Tangrams
open Certificate

theorem concrete_local : Upper.LocalAvoidance ConcreteWindow17.code := by
  apply local_from_rows Exceptional.flag_reject_weighted
  · intro a
    have parts : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 := by omega
    rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
    · have he : a = (0 : Fin 17) := Fin.ext h0
      subst a
      exact Row0.interior
    · have he : a = (1 : Fin 17) := Fin.ext h1
      subst a
      exact Row1.interior
    · have he : a = (2 : Fin 17) := Fin.ext h2
      subst a
      exact Row2.interior
    · have he : a = (3 : Fin 17) := Fin.ext h3
      subst a
      exact Row3.interior
    · have he : a = (4 : Fin 17) := Fin.ext h4
      subst a
      exact Row4.interior
    · have he : a = (5 : Fin 17) := Fin.ext h5
      subst a
      exact Row5.interior
    · have he : a = (6 : Fin 17) := Fin.ext h6
      subst a
      exact Row6.interior
    · have he : a = (7 : Fin 17) := Fin.ext h7
      subst a
      exact Row7.interior
    · have he : a = (8 : Fin 17) := Fin.ext h8
      subst a
      exact Row8.interior
    · have he : a = (9 : Fin 17) := Fin.ext h9
      subst a
      exact Row9.interior
    · have he : a = (10 : Fin 17) := Fin.ext h10
      subst a
      exact Row10.interior
    · have he : a = (11 : Fin 17) := Fin.ext h11
      subst a
      exact Row11.interior
    · have he : a = (12 : Fin 17) := Fin.ext h12
      subst a
      exact Row12.interior
    · have he : a = (13 : Fin 17) := Fin.ext h13
      subst a
      exact Row13.interior
    · have he : a = (14 : Fin 17) := Fin.ext h14
      subst a
      exact Row14.interior
    · have he : a = (15 : Fin 17) := Fin.ext h15
      subst a
      exact Row15.interior
    · have he : a = (16 : Fin 17) := Fin.ext h16
      subst a
      exact Row16.interior
  · intro a b distinct
    have parts : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 := by omega
    rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
    · have he : a = (0 : Fin 17) := Fin.ext h0
      subst a
      exact Row0.crossing b distinct
    · have he : a = (1 : Fin 17) := Fin.ext h1
      subst a
      exact Row1.crossing b distinct
    · have he : a = (2 : Fin 17) := Fin.ext h2
      subst a
      exact Row2.crossing b distinct
    · have he : a = (3 : Fin 17) := Fin.ext h3
      subst a
      exact Row3.crossing b distinct
    · have he : a = (4 : Fin 17) := Fin.ext h4
      subst a
      exact Row4.crossing b distinct
    · have he : a = (5 : Fin 17) := Fin.ext h5
      subst a
      exact Row5.crossing b distinct
    · have he : a = (6 : Fin 17) := Fin.ext h6
      subst a
      exact Row6.crossing b distinct
    · have he : a = (7 : Fin 17) := Fin.ext h7
      subst a
      exact Row7.crossing b distinct
    · have he : a = (8 : Fin 17) := Fin.ext h8
      subst a
      exact Row8.crossing b distinct
    · have he : a = (9 : Fin 17) := Fin.ext h9
      subst a
      exact Row9.crossing b distinct
    · have he : a = (10 : Fin 17) := Fin.ext h10
      subst a
      exact Row10.crossing b distinct
    · have he : a = (11 : Fin 17) := Fin.ext h11
      subst a
      exact Row11.crossing b distinct
    · have he : a = (12 : Fin 17) := Fin.ext h12
      subst a
      exact Row12.crossing b distinct
    · have he : a = (13 : Fin 17) := Fin.ext h13
      subst a
      exact Row13.crossing b distinct
    · have he : a = (14 : Fin 17) := Fin.ext h14
      subst a
      exact Row14.crossing b distinct
    · have he : a = (15 : Fin 17) := Fin.ext h15
      subst a
      exact Row15.crossing b distinct
    · have he : a = (16 : Fin 17) := Fin.ext h16
      subst a
      exact Row16.crossing b distinct

theorem five_is_least : Admits 5 ∧ ∀ q, Admits q → 5 ≤ q :=
  least_of_upper (ConcreteWindow17.five_letter_upper concrete_local)

#print axioms five_is_least
end Tangrams
