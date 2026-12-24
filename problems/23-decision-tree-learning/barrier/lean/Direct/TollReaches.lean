import Direct.TollBalance
import Direct.TollFocus

/-! The final pivot of a side computation leaves its whole price available. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {q : Fb I}
    {k n : ℕ} {Y Z : Finset I} {a : I → ℕ} {p i : I}

/-- A mark that remains relevant contributes its entire price to at
least one surviving minimal negative certificate. -/
theorem unspent (inc : increasing q) (h : possible q p Y Z) (a : I → ℕ) :
    2^(a p) ≤ total q Y a := by
  have pos := stay_active inc h a
  obtain ⟨N,e⟩ : (stratum q p Y).Nonempty := by
    by_contra bad
    rw [reserve,not_nonempty_iff_eq_empty.mp bad,sum_empty] at pos
    omega
  obtain ⟨t,mem⟩ := mem_filter.mp e
  have v : a p ≤ ∑ j ∈ N, a j := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) mem
  have totalOne := single_le_sum (s := pools q Y) (f := weight a) (fun _ _ => Nat.zero_le _) t
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) v) totalOne

/-- Z is the eligible side set. No member of the reserved set is eligible.
Here just the particular mark still relevant at the end needs to be tracked. -/
inductive Reaches (q : Fb I) (k : ℕ) (p : I) : Finset I → Finset I → (I → ℕ) → ℕ → Prop
  | endAt {Y Z a} (inc : increasing q) (active : possible q p Y univ) :
      Reaches q k p Y Z a 0
  | direct {Y Z a i n} (h : Choice q k Y Z a i) (free : a i = 0) (b : Bool)
      (tail : Reaches q k p (if b then insert i Y else Y) (Z.erase i) a n) :
      Reaches q k p Y Z a (n + if b then 1 else 0)
  | wait {Y Z a i n} (h : Choice q k Y Z a i)
      (high : 2 ≤ a i) (tail : Reaches q k p Y Z (debit a i) n) :
      Reaches q k p Y Z a (n+1)
  | call {Y Z a i n} (h : Choice q k Y Z a i) (last : a i = 1) (b : Bool)
      (tail : Reaches q k p (if b then insert i Y else Y) (Z.erase i) (debit a i) n) :
      Reaches q k p Y Z a (n+1)

omit [Fintype I] in
theorem held (off : p ∉ Z) (member : i ∈ Z) :
    p ∉ Z.erase i ∧ debit a i p = a p := by
  have ne : p ≠ i := by rintro rfl; exact off member
  simp [debit,off,ne]

theorem Reaches.balance (path : Reaches q k p Y Z a n) (off : p ∉ Z) :
    ∃ w, 2^(a p) ≤ w ∧ Balance (2*k) (total q Y a) n w := by
  induction path with
  | endAt inc active => exact ⟨_,unspent inc active _,.endAt _⟩
  | direct h _ b _ ih =>
    obtain ⟨w,price,tail⟩ := ih (fun e => off (mem_erase.mp e).2)
    refine ⟨w,price,?_⟩
    cases b
    · exact tail
    exact .step h.direct tail
  | @wait Y Z a i n h z _ ih =>
    obtain ⟨w,price,tail⟩ := ih off
    rw [(held off h.eligible).2] at price
    exact ⟨w,price,.step (h.paid (by omega)) tail⟩
  | @call Y Z a i n h z b _ ih =>
    obtain ⟨w,price,tail⟩ := ih (held (a := a) off h.eligible).1
    rw [(held off h.eligible).2] at price
    refine ⟨w,price,?_⟩
    have fall := h.paid (by omega)
    cases b
    · exact .step fall tail
    exact .step (fall.next (after_response ..)) tail

end Direct.Toll
