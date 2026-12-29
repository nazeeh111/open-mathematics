import ComplementChart
import ComplementWitness

namespace UniversalInvolutionGroup.ColourDescent.Small

open CayleyPaths CayleyRelators

theorem walk_code (seed : Seed) (i : Mark) (u : Three) (c : Code)
    (h : projected i u = (chart seed i).eval c) (w : List Comark) :
    projected i (walk (canonical 3) u w) = (chart seed i).eval (w.foldl Code.step c) := by
  induction w generalizing u c with
  | nil => exact h
  | cons j tail ih =>
    rw [walk, List.foldl_cons]
    apply ih
    change projected i (mul u (gen j)) = _
    rw [projected_mul, h, ← chart_letter seed i j, Chart.move]

theorem value_code (seed : Seed) (i : Mark) (w : List Comark) :
    projected i (value (canonical 3) w) = (chart seed i).eval (run w) :=
  walk_code seed i one Code.origin rfl w

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem check_rows : ∀ a b c p q r v w : Bool, row ⟨a,b,c,p,q,r,v,w⟩ := by decide +kernel

theorem covered (c : Code) : row c := by
  cases c
  exact check_rows _ _ _ _ _ _ _ _

theorem complement (seed : Seed) : reduction.ComplementTest := by
  intro i x ne
  obtain ⟨c,hc,hp⟩ := encode seed i x
  have range := basis.parity_range i x ne
  rw [hp] at range
  obtain ⟨valid,eq⟩ := covered c range
  let w := (recipe c).word
  have h := basis.test_witness seed i _ ((recipe c).sound valid)
  have w_eq : projected i (value (canonical 3) w) = projected i x := by
    rw [value_code seed, show run w = c from eq, hc]
  change Q.Commutes (reduction.mark i) (Q.conj (reduction.mark i) (projected i x))
  rw [← w_eq]
  exact h

theorem collapse_of_seed (seed : Seed) : ∀ z, z = reduction.G.one :=
  reduction.collapse_of_complement (complement seed)

end UniversalInvolutionGroup.ColourDescent.Small
