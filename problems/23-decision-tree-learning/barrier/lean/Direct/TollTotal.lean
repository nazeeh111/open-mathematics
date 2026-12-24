import Direct.TollDistribute

/-! Sum all products simultaneously, allowing arbitrary interleaving in the raw comparator. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k n : ℕ} {r : I}

omit [Fintype I] [DecidableEq J] [Fintype J] in
theorem Frame.outside (d : Frame S g q f k) (no : ¬∃ i, r ∈ S i) :
    atBit f r false = f := by
  funext x
  rw [atBit,d.law,d.law]
  apply congrArg q
  funext j
  exact pin_else (d.blocks.localize j) (fun a => no ⟨j,a⟩) _ _

theorem build_bound (smaller : ∀ h : Fb I, bounded J h k (V h)) (t : Ch f n) :
    bounded J f (k+1) n := by
  induction t with
  | leaf b =>
    intro S g q d
    rw [d.dead (dead_flat _)]
    omega
  | @ask f r l m ta tb left right =>
    intro S g q d
    by_cases low : ∃ i, atBit q i false = Crown.flat false
    · obtain ⟨i,h⟩ := low
      have limit := V_lower (Ch.ask r ta tb)
      exact (d.forced_step h smaller).trans (Nat.mul_le_mul_left _ limit)
    by_cases root : ∃ i, r ∈ S i
    · obtain ⟨i,hi⟩ := root
      have safe : atBit q i false ≠ Crown.flat false := fun h => low ⟨i,h⟩
      have a := d.piece hi safe left
      have b := d.piece hi safe right
      apply (d.distribute r i).trans
      apply (Nat.add_le_add a b).trans
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (le_max_right _ _)
    rw [d.outside root] at left
    exact (left _ _ _ d).trans (Nat.mul_le_mul_left _ (by omega))

theorem bound_all (I J : Type) [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] (k : ℕ) :
    ∀ h : Fb I, bounded J h k (V h) := by
  induction k with
  | zero =>
    intro h S g q d
    have dead : ¬live h := by
      rintro ⟨x,y,e⟩
      have compat : live q :=
        ⟨(fun j => g j x),(fun j => g j y),by rw [← d.law,← d.law]; exact e⟩
      have := d.small.pos compat
      omega
    rw [d.dead dead]
    omega
  | succ k ih => exact fun h => build_bound ih (V_realized h)

theorem Frame.weighted (d : Frame S g q f k) :
    budget q (costs g) ≤ 2*k*V f :=
  bound_all I J k f _ _ _ d

end Direct.Toll
