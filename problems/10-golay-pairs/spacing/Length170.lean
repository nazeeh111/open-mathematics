import Lag168
import Decimation

/-! At length 170 every directed congruence of spacing greater than
one at 17 supplies an actual solution of one of the short energies.
At the full odd modulus it is impossible directly. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

variable {x y : Golay.Row} {d e : ℕ} {G : Data d e} {u h s : ℤ}

lemma no_class (hx : Golay.binary 170 x) (hy : Golay.binary 170 y)
    (hc : Golay.complementary 170 x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints 170 x y u G) (hh : 1<h)
    (c : concentrated h s G.a G.b) : False := by
  have l:=bound c (by decide) hx hy hc hu rhs
  rcases show h=2 ∨ h=3 ∨ h=4 by omega with h|h
  · subst h
    exact odd_case (m:=85) (by decide) (by decide) hx hy hc hu rhs c
  · exact three_four hx hy hc hu rhs h c

theorem whole (hx : Golay.binary 170 x) (hy : Golay.binary 170 y)
    (hc : Golay.complementary 170 x y) :
    ∃ (u : ℤ) (G : Data 85 1), (u=1 ∨ u= -1) ∧ Endpoints 170 x y u G ∧
      ∀ h s, 1<h → ¬direction G h s := by
  obtain ⟨u,G,hu,t,r⟩:=full_binary (d:=85) (by decide) (by decide) hx hy hc
  exact ⟨u,G,hu,t,fun h s hh p => no_class hx hy hc hu t hh (r h s p)⟩

theorem seventeen (hx : Golay.binary 170 x) (hy : Golay.binary 170 y)
    (hc : Golay.complementary 170 x y) :
    ∃ (u : ℤ) (G : Data 17 5), (u=1 ∨ u= -1) ∧ Endpoints 170 x y u G ∧
      ∀ h s, 1<h → direction G h s →
        ∃ a b, GolayDual.congr 17 G.C G.E a b ∧ (mass a b=17 ∨ mass a b=34) := by
  obtain ⟨u,G,hu,t,r⟩:=at_seventeen hx hy hc
  refine ⟨u,G,hu,t,?_⟩
  intro h s hh p
  exact (r h s p).resolve_left (no_class hx hy hc hu t hh)

#print axioms no_class
#print axioms whole
#print axioms seventeen
end
end GolaySpacing
