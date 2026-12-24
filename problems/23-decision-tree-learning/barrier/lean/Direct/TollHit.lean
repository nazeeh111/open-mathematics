import Direct.TollRank

/-! A most frequent available coordinate covers at least one width fraction of the weight. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I} {h : ℕ}

def pools (q : Fb I) (Y : Finset I) : Finset (Finset I) :=
  (zeros q).filter (fun N => ∀ i ∈ N, i ∉ Y)

def forces (Y Z : Finset I) : Input I := fun i => decide (i ∈ Y ∨ i ∈ Z)

/-- A positive certificate at the upper corner intersects every retained
negative term on an untested coordinate. -/
theorem pool_hits (Y Z : Finset I) (up : increasing q) (w : short q h)
    (active : q (forces Y Z) = true) :
    ∃ C : Finset I, C.card ≤ h ∧ C ⊆ Z ∧
      ∀ N ∈ pools q Y, ∃ i ∈ C, i ∈ N := by
  obtain ⟨P,k,d⟩ := w _ active
  refine ⟨P ∩ Z,(card_le_card inter_subset_left).trans k,inter_subset_right,?_⟩
  intro N t
  obtain ⟨e,no⟩ := mem_filter.mp t
  by_contra dis
  let b : Input I := fun i => if i ∈ P then forces Y Z i else false
  have val := d b (by intro j hj; simp [b,hj])
  have high : q (bans N) = true := by
    apply up _ _ _ val
    intro i hb
    by_cases ip : i ∈ P
    · by_cases inside : i ∈ N
      · have hz : i ∈ Z := by simpa [b,ip,forces,no _ inside] using hb
        exact (dis ⟨i,mem_inter.mpr ⟨ip,hz⟩,inside⟩).elim
      simp [bans,inside]
    simp [b,ip] at hb
  rw [(mem_zeros.mp e).1] at high
  contradiction

def vote (L : Finset (Finset I)) (w : Finset I → ℕ) (i : I) :=
  ∑ N ∈ L, if i ∈ N then w N else 0

omit [Fintype I] in
theorem all_votes {L : Finset (Finset I)} (w : Finset I → ℕ) (C : Finset I)
    (hit : ∀ N ∈ L, ∃ i ∈ C, i ∈ N) : (∑ N ∈ L, w N) ≤ ∑ i ∈ C, vote L w i := by
  simp only [vote]
  rw [sum_comm]
  refine sum_le_sum fun N hN => ?_
  obtain ⟨i,ip,it⟩ := hit N hN
  have low := single_le_sum (s := C) (f := fun j => if j ∈ N then w N else 0)
    (fun j _ => Nat.zero_le _) ip
  simpa only [if_pos it] using low

theorem at_least (Y Z : Finset I) (up : increasing q) (u : short q h)
    (active : q (forces Y Z) = true) (w : Finset I → ℕ) (i : I)
    (maximal : ∀ j ∈ Z, vote (pools q Y) w j ≤ vote (pools q Y) w i) :
    (∑ N ∈ pools q Y, w N) ≤ h * vote (pools q Y) w i := by
  obtain ⟨C,k,sub,hits⟩ := pool_hits Y Z up u active
  apply (all_votes w C hits).trans
  have p := sum_le_card_nsmul C _ _ (fun j hj => maximal j (sub hj))
  exact le_trans p (Nat.mul_le_mul_right _ k)

end Direct.Toll
