import Middle
import Opposite
import Jung
import Rounding
import Agree
import MinorHeight

open CriticalFrames CriticalFrames.Middle CriticalFrames.Geometry
open Finset
noncomputable section

/-- In dimension seven, a four-unit bound on tested log differences bounds every log difference by sixteen. -/
theorem slice13 (f : Finset (Fin 13) → ℝ)
    (test : ∀ j, j ≠ 0 → ∀ S T, Context 6 0 j S → Context 6 0 j T →
        (S \ T).card = 3 → edge f 0 j S - edge f 0 j T ≤ 4) :
    ∀ i j, i ≠ j → ∀ S T, Context 6 i j S → Context 6 i j T →
      edge f i j S - edge f i j T ≤ 16 := by
  obtain ⟨g,_,gc⟩ := Middle.fixed (k:=6) (by decide)
    (by simp : Fintype.card (Fin 13) = 2*6+1) 0 f 4 (by norm_num) test
  intro i j h S T hs ht
  have c := Middle.converse f g _ gc i j h S T hs ht
  norm_num at c
  linarith only [c]

/-- Changing two gains in opposite directions preserves the product. -/
theorem direct (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ((2:ℝ) * (x/y)) * (7 * (y/x)) = 14 := by
  rw [Opposite.invariant 2 7 x y hx hy]
  norm_num

/-- The half step belongs to the cell on its right. -/
theorem rounded_half : Rounding.cell ((7:ℝ)+1/2) ≠ 7 := by
  rw [ne_eq, Rounding.cell_iff]
  norm_num

/-- No squared radius of 7/10 suffices even for all triples of squared diameter one. -/
theorem sharp_obstruction :
    ¬ ∀ a b c : Vec 2, Recovery.delta a b=1 → Recovery.delta b c=1 → Recovery.delta a c=1 →
    ∃ z, max (Recovery.delta z a) (max (Recovery.delta z b) (Recovery.delta z c)) ≤ 7/10 := by
  intro h
  obtain ⟨a,b,c,p,q,r,s⟩ := Jung.planar_example
  obtain ⟨z,hz⟩ := h a b c p q r
  linarith [s z]

/-- Five words with at most two agreements per pair cannot fit in the stated six-dimensional ball. -/
theorem no_fifth (X : Fin 5 → Fin 6 → ℕ) (z : Fin 6 → ℝ)
    (he : ∀ u v, u ≠ v → (∑ i, if X v i=X u i then (1:ℝ) else 0) ≤ 2)
    (ball : ∀ u, (∑ i,(↑(X u i)-z i)^2) ≤ 1) : False := by
  have h := Agreement.inside_ball X z 3 (by norm_num)
    (by rw [show (3:ℝ)-1=2 by norm_num]; exact he) (by intro u; have b:=ball u; norm_num; linarith)
  norm_num at h

/-- A four-term instance of the angular estimate for the first two lattice minima. -/
theorem radial (v : Equiv.Perm (Fin 4)) (r g : Fin 4 → ℝ)
    (hr : ∀ i, 0 < r i) (h : ∑ i,(r i)^2 = 2)
    (hb : ∀ i, 1 ≤ (2:ℝ)*(r i*r (v i))*g i) :
    4 ≤ ∑ i,g i := by
  have c := MinorHeight.first_two r g v 2 hr h hb
  norm_num at c
  linarith

#print axioms slice13
#print axioms direct
#print axioms rounded_half
#print axioms sharp_obstruction
#print axioms no_fifth
#print axioms radial
