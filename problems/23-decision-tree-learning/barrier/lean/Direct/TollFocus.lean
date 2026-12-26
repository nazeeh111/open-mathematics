import Direct.TollNinth
import Direct.TollLive

/-! Recover a permissible first test without touching a distinguished slot. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I} {k : ℕ}
    {p i : I} {Y Z : Finset I} {a : I → ℕ}

def possible (q : Fb I) (p : I) (Y Z : Finset I) :=
  ∃ W : Finset I, Y ⊆ W ∧ W ⊆ Y ∪ Z ∧
    q (forces W ∅) = false ∧ q (forces (insert p W) ∅) = true

theorem stay_active (up : increasing q) (h : possible q p Y Z) (a : I → ℕ) :
    0 < reserve q p Y a := by
  obtain ⟨W,sub,_,negativeW,positiveW⟩ := h
  obtain ⟨N,hn⟩ := surviving W negativeW
  obtain ⟨base,none⟩ := mem_filter.mp hn
  have point : p ∈ N := by
    by_contra no
    have target : q (bans N) = true := by
      apply up _ _ _ positiveW
      intro j hj
      have mem : j = p ∨ j ∈ W := by simpa [forces] using hj
      have off : j ∉ N := by
        rcases mem with rfl|m
        · exact no
        exact fun t => none _ t m
      simp [bans,off]
    rw [(mem_zeros.mp base).1] at target
    contradiction
  have now : N ∈ stratum q p Y := mem_filter.mpr ⟨mem_filter.mpr
    ⟨base,fun j hj hY => none _ hj (sub hY)⟩,point⟩
  have top := single_le_sum (s := stratum q p Y) (f := weight a) (fun _ _ => Nat.zero_le _) now
  exact lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) top

structure Focus (q : Fb I) (k : ℕ) (p : I) (Y Z : Finset I) (a : I → ℕ) (i : I) : Prop where
  up : increasing q
  small : short q k
  available : possible q p Y Z
  hidden : p ∉ Z
  work : q (forces Y Z) = true
  member : i ∈ Z
  greedy : ∀ j ∈ Z, vote (stratum q p Y) (weight a) j ≤ vote (stratum q p Y) (weight a) i

theorem Focus.amount (h : Focus q k p Y Z a i) :
    reserve q p Y a ≤ k * vote (stratum q p Y) (weight a) i := by
  obtain ⟨C,size,subset,hits⟩ := pool_hits Y Z h.up h.small h.work
  have hit : ∀ N ∈ stratum q p Y, ∃ j ∈ C, j ∈ N :=
    fun N e => hits N (mem_filter.mp e).1
  apply (all_votes (weight a) C hit).trans
  exact le_trans (sum_le_card_nsmul C _ _ (fun j hj => h.greedy _ (subset hj)))
    (Nat.mul_le_mul_right _ size)

theorem get_focus (up : increasing q) (w : short q k) (v : possible q p Y Z)
    (secret : p ∉ Z) (on : q (forces Y Z) = true) (a : I → ℕ) :
    ∃ i, Focus q k p Y Z a i := by
  have nz : Z.Nonempty := by
    by_contra e
    have zero := not_nonempty_iff_eq_empty.mp e
    obtain ⟨W,s,t,ne,_⟩ := v
    rw [zero,union_empty] at t
    rw [zero,Subset.antisymm s t,ne] at on
    contradiction
  obtain ⟨i,hi,h⟩ := exists_max_image Z (vote (stratum q p Y) (weight a)) nz
  exact ⟨i,up,w,v,secret,on,hi,h⟩

end Direct.Toll
