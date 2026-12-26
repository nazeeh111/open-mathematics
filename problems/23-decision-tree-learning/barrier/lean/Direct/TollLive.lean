import Direct.TollDrop

/-! A live cell retains a negative term and has a participating test. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I}

theorem surviving (Y : Finset I) (p : q (forces Y ∅) = false) :
    (pools q Y).Nonempty := by
  let L := (univ \ Y).powerset.filter (fun N => q (bans N) = false)
  have all : bans (univ \ Y) = forces Y ∅ := by
    funext i
    simp [bans,forces]
  have hit : L.Nonempty := ⟨univ \ Y,mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl,by rwa [all]⟩⟩
  obtain ⟨N,hN,sm⟩ := exists_min_image L Finset.card hit
  obtain ⟨sub,e⟩ := mem_filter.mp hN
  refine ⟨N,mem_filter.mpr ⟨mem_zeros.mpr ⟨e,?_⟩,?_⟩⟩
  · intro i hi
    have eq : Crown.pin (bans N) i true = bans (N.erase i) := by
      funext j
      by_cases same : j = i <;> simp [Crown.pin,bans,same]
    rw [eq]
    apply Bool.eq_true_of_not_eq_false
    intro wrong
    have t : N.erase i ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i N).trans
        (mem_powerset.mp sub)),wrong⟩
    exact Nat.not_lt.mpr (sm _ t) (card_erase_lt_of_mem hi)
  intro i hi
  exact (mem_sdiff.mp (mem_powerset.mp sub hi)).2

theorem nonzero (Y : Finset I) (a : I → ℕ) (p : q (forces Y ∅) = false) :
    0 < total q Y a := by
  obtain ⟨N,h⟩ := surviving Y p
  have t := single_le_sum (s := pools q Y) (f := weight a) (fun _ _ => Nat.zero_le _) h
  exact lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) t

theorem find_choice {k : ℕ} (Y Z : Finset I) (a : I → ℕ)
    (small : short q k) (up : increasing q) (off : q (forces Y ∅) = false)
    (on : q (forces Y Z) = true) : ∃ i, Choice q k Y Z a i := by
  have p : Z.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,off] at on
    contradiction
  obtain ⟨i,hi,h⟩ := exists_max_image Z (vote (pools q Y) (weight a)) p
  exact ⟨i,up,small,on,hi,h⟩

end Direct.Toll
