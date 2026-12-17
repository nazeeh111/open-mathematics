import Direct.OverlapPath

/-! A capped query program. The input oracle and the fair table are
its only data apart from public size limits. The cap is enforced even
for an oracle outside the promise or an inaccurate table. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

open Reads
variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I} {S : Finset I}
  {v : Input I} {T : Finset (Finset I)} {d b m : ℕ} {z : Tape I d}

def build (z : Tape I d) (f : Fn I) (b : ℕ) : ℕ → UniformBarrier.Tree I
  | 0 => .leaf (f (fun _ => false))
  | steps+1 =>
    let B := grow z f d
    if 0 < B.card ∧ B.card ≤ b then
      segment (fun y => build z (pin B y f) (b - B.card) steps) (fun _ => false) B.toList
    else .leaf (f (fun _ => false))

theorem max_depth (z : Tape I d) (f : Fn I) (b steps : ℕ) :
    height (build z f b steps) ≤ b := by
  induction steps generalizing f b with
  | zero => simp [build,height]
  | succ k ih =>
    rw [build]
    try dsimp only
    split
    next h =>
      refine (segment_cost _ _ _ _ (fun _ => ih _ _)).trans ?_
      rw [length_toList]
      omega
    simp [height]

theorem builds (small : Low d f) (ok : Closed z f) (lim : Capacity m f)
    (hist : History m b f S v T) (steps : ℕ) (fuel : b ≤ steps) (x : Input I) :
    (build z (pin S v f) b steps).run x = pin S v f x := by
  induction steps generalizing S v T b with
  | zero =>
    have good := full_block (pin S v f) d (pin_low small _ _) (ok S v)
    rcases good with ⟨_,flat⟩|⟨ne,live⟩
    · exact flat _ _
    have yes := (hist.more lim ne live).1
    have hn := card_pos.mpr ne
    omega
  | succ k ih =>
    have good := full_block (pin S v f) d (pin_low small _ _) (ok S v)
    rw [build]
    try dsimp only
    split
    next h =>
      rcases good with ⟨e,_⟩|⟨ne,live⟩
      · rw [e,card_empty] at h
        omega
      let B := grow z (pin S v f) d
      let y := fixBits B x (fun _ => false)
      rw [segment_run,toList_toFinset]
      have step := hist.more lim ne live
      have avail : b-B.card ≤ k := by unfold B; omega
      have cont := ih (step.2 y) avail
      rw [← commuteFix] at cont
      exact cont.trans (restrict_run _ _ _)
    next h =>
      rcases good with ⟨_,flat⟩|⟨ne,live⟩
      · exact flat _ _
      exact False.elim (h ⟨card_pos.mpr ne,(hist.more lim ne live).1⟩)

theorem success (small : Low d f) (lim : Capacity m f) :
    3 * Fintype.card (Tape I d) ≤ 4 *
    (univ.filter fun z : Tape I d => ∀ x, (build z f m m).run x = f x).card := by
  let right := fun z : Tape I d => Honest z (allChecks f d)
  have sub : (univ.filter right) ⊆
      (univ.filter fun z : Tape I d => ∀ x, (build z f m m).run x = f x) := by
    intro z hz
    have hit : Honest z (allChecks f d) := (mem_filter.mp hz).2
    have ok : Closed z f := by
      intro S y g hg
      exact hit _ (mem_biUnion.mpr ⟨(S,y),mem_univ _,hg⟩)
    have init := builds small ok lim (start f m (fun _ => false)) m le_rfl
    have e : pin ∅ (fun _ => false) f = f := by
      funext x
      have same : fixBits ∅ (fun _ => false) x = x := by funext i; simp [fixBits]
      rw [pin,same]
    rw [e] at init
    exact mem_filter.mpr ⟨mem_univ _,init⟩
  have split := filter_card_add_filter_neg_card_eq_card (s := univ) right
  rw [card_univ] at split
  have bad : 4 * (univ.filter fun z => ¬ right z).card ≤ Fintype.card (Tape I d) :=
    reliable small
  exact (show 3 * Fintype.card (Tape I d) ≤ 4 * (univ.filter right).card by omega).trans
    (Nat.mul_le_mul_left _ (card_le_card sub))

def expense (n d b : ℕ) := (2^d * probe n d + 1) * 2^(2*b)

theorem unit_le (n d b : ℕ) : 1 ≤ expense n d b :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))

theorem enough_cost (n d b : ℕ) :
    price n d d + 1 ≤ expense n d b := by
  have one : 2^d * probe n d + 1 ≤ expense n d b :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have eq := price_bound n d d
  omega

theorem step_expense (n d b r : ℕ) (lo : 0 < r) (hi : r ≤ b) :
    price n d d + 2^r * expense n d (b-r) ≤ expense n d b := by
  have step : 2 * (2^r * expense n d (b-r)) ≤ expense n d b := by
    have less : 1+r+2*(b-r) ≤ 2*b := by omega
    unfold expense
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (2^d * probe n d + 1)
      (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) less))
    rw [pow_add,pow_add,pow_one]
    ring
  have base := enough_cost n d (b-r)
  have lower : expense n d (b-r) ≤ 2^r * expense n d (b-r) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  omega

theorem reads_build (z : Tape I d) (steps b : ℕ) :
    Reads (expense (Fintype.card I) d b) (fun f => build z f b steps) := by
  induction steps generalizing b with
  | zero => simpa only [build] using read_leaf.more (unit_le (Fintype.card I) d b)
  | succ k ih =>
    let n := Fintype.card I
    let step := fun (B : Finset I) (f : Fn I) =>
      if 0 < B.card ∧ B.card ≤ b then
        segment (fun y => build z (pin B y f) (b - B.card) k) (fun _ => false) B.toList
      else UniformBarrier.Tree.leaf (I := I) (f (fun _ => false))
    have next : ∀ B, Reads (expense n d b - price n d d) (step B) := by
      intro B
      by_cases h : 0 < B.card ∧ B.card ≤ b
      · simp only [step,if_pos h]
        have c := build_segment
          (C := fun y f => build z (pin B y f) (b-B.card) k)
          (fun y => (ih _).restrict B y) (fun _ => false) B.toList
        refine c.more ?_
        rw [length_toList]
        have cost := step_expense n d b B.card h.1 h.2
        unfold n at *
        omega
      simp only [step,if_neg h]
      refine read_leaf.more ?_
      have fee := enough_cost n d b
      omega
    have charge := follow step (obtain_block z d) next
    have cap : price n d d + (expense n d b - price n d d) ≤ expense n d b := by
      have h := enough_cost n d b
      omega
    simpa only [step,build,n] using charge.more cap

end Direct.Overlap
