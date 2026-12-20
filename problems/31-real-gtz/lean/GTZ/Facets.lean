import GTZ.Envelopes
import GTZ.Away

/-! Linear inequalities for a hypothetical point outside every terminal box. -/
namespace GTZ.Cert
open Pack

structure Candidate (p : Vector20) : Prop where
  hc : Coordinates p
  hb : ∀ i, |p i| ≤ 1
  ho : OrderedBox p
  hf : Filters (squares p)
  hn : ¬ ∃ s : Shape, s.contains p

inductive Facet where
  | qpos (i : Index)
  | qmax (i : Index)
  | pmin (i : Index)
  | pmax (i : Index)
  | dom (i : Index)
  | domPos (i : Index)
  | domNeg (i : Index)
  | orderQ (k : Fin 4)
  | orderP (k : Fin 4)
  | weak (i : Index)
  | score (i : Index)
  | nearA (i : Index)
  | nearB (i : Index)
  | away (s : Shape)
  | reverseScore (i : Index)

private def orderPair : Fin 4 → Index × Index := ![(1,2),(2,3),(2,4),(4,7)]

/-- A row whose hypotheses have not been established contributes zero. -/
def Facet.code (x : Domain) : Facet → Code
  | .qpos i => Q i
  | .qmax i => (Q 0).sub (Q i)
  | .pmin i => (Q 0).add (P i)
  | .pmax i => (Q 0).sub (P i)
  | .dom i => if 1 ≤ i.val ∧ i.val ≤ 9 then (Q 1).sub (Q i) else zero
  | .domPos i => if 1 ≤ i.val ∧ i.val ≤ 9 then (P 1).sub (P i) else zero
  | .domNeg i => if 1 ≤ i.val ∧ i.val ≤ 9 then (P 1).add (P i) else zero
  | .orderQ k => (Q (orderPair k).1).sub (Q (orderPair k).2)
  | .orderP k => (P (orderPair k).1).sub (P (orderPair k).2)
  | .weak i => (((near i).mul 25).sub ((Q i).mul 125)).add (Q (opp i))
  | .score i => if x.yes i then
      ((((near i).mul 25).sub ((Q i).mul 125)).sub ((near (opp i)).mul 5)).add (Q (opp i))
    else zero
  | .nearA i => if x.no i then (near i).sub ((Q i).mul 10) else zero
  | .nearB i => if x.no i then (near (opp i)).sub ((Q i).mul 25) else zero
  | .away s => if ∀ i : Index, s.active i = true → x.yes i = true then
      ((inactive s).mul 160000).sub (Q 0)
    else zero
  | .reverseScore i => if x.no i then
      (((((Q i).mul 125).sub ((near i).mul 25)).add ((near (opp i)).mul 5))).sub (Q (opp i))
    else zero

variable {p : Vector20}

private theorem q_bound (hp : Candidate p) (i : Index) : squares p i ≤ 1 :=
  (sq_le_sq.mpr ((hp.hb i).trans (le_abs_self (1 : ℝ)))).trans (one_pow _).le

private theorem dom_bound (hp : Candidate p) (i : Index) (hi : 1 ≤ i.val ∧ i.val ≤ 9) :
    |p i| ≤ p 1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hp.ho.largest
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    fin_cases i <;> first | decide | exact absurd hi (by decide)
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem ordered_pair (hp : Candidate p) (k : Fin 4) :
    0 ≤ p (orderPair k).2 ∧ p (orderPair k).2 ≤ p (orderPair k).1 := by
  have h2 := hp.ho.row_sign.trans hp.ho.upper_row
  have h4 := hp.ho.col_sign.trans hp.ho.left_col
  fin_cases k
  · exact ⟨h2, (le_abs_self _).trans hp.ho.largest.2.1⟩
  · exact ⟨hp.ho.row_sign, hp.ho.upper_row⟩
  · exact ⟨h4, hp.ho.orient⟩
  · exact ⟨hp.ho.col_sign, hp.ho.left_col⟩

private theorem weak_bound (hp : Candidate p) (i : Index) :
    0 ≤ nearSum (squares p) i * 25 - squares p i * 125 + squares p (opp i) := by
  rcases hp.hf i with h | h
  · have b : 0 ≤ nearSum (squares p) (opp i) :=
      Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg (p (step (opp i) a b))
    linarith only [b, h]
  · have hq (j : Index) : 0 ≤ squares p j := sq_nonneg _
    linarith only [h.1, hq i, hq (opp i)]

set_option maxHeartbeats 1800000 in
theorem facet_valid {p : Vector20} {x : Domain} (hp : Candidate p) (hx : Holds x p)
    (f : Facet) : Valid p (Facet.code x f) := by
  have hz : Valid p zero := ⟨_, rep_zero _, le_rfl⟩
  have h1 := unit_code hp.hc
  cases f <;> rw [Facet.code]
  · exact ⟨_, repQ p _, sq_nonneg _⟩
  · exact ⟨_, h1.sub (repQ p _), sub_nonneg.mpr (q_bound hp _)⟩
  · rename_i i
    exact ⟨_, h1.add (repP hp.hc i), by linarith only [(abs_le.mp (hp.hb i)).1]⟩
  · exact ⟨_, h1.sub (repP hp.hc _), sub_nonneg.mpr (abs_le.mp (hp.hb _)).2⟩
  · rename_i i
    split
    next hi =>
      exact ⟨_, (repQ p 1).sub (repQ p i),
        sub_nonneg.mpr (sq_le_sq.mpr ((dom_bound hp i hi).trans (le_abs_self _)))⟩
    exact hz
  · rename_i i
    split
    next hi =>
      exact ⟨_, (repP hp.hc 1).sub (repP hp.hc i),
        sub_nonneg.mpr ((le_abs_self _).trans (dom_bound hp i hi))⟩
    exact hz
  · rename_i i
    split
    next hi =>
      exact ⟨_, (repP hp.hc 1).add (repP hp.hc i),
        by linarith only [(abs_le.mp (dom_bound hp i hi)).1]⟩
    exact hz
  · rename_i k
    have h := ordered_pair hp k
    exact ⟨_, (repQ p _).sub (repQ p _), sub_nonneg.mpr (pow_le_pow_left₀ h.1 h.2 2)⟩
  · rename_i k
    exact ⟨_, (repP hp.hc _).sub (repP hp.hc _), sub_nonneg.mpr (ordered_pair hp k).2⟩
  · rename_i i
    refine ⟨_, (((repNear p i).mul 25).sub ((repQ p i).mul 125)).add (repQ p (opp i)), ?_⟩
    simpa only [Int.cast_ofNat] using weak_bound hp i
  · rename_i i
    split
    next hi =>
      refine ⟨_, ((((repNear p i).mul 25).sub ((repQ p i).mul 125)).sub
        ((repNear p (opp i)).mul 5)).add (repQ p (opp i)), ?_⟩
      simp only [Int.cast_ofNat]
      linarith only [score_formula (squares p) i, hx.yes i hi]
    exact hz
  · rename_i i
    split
    next hi =>
      refine ⟨_, (repNear p i).sub ((repQ p i).mul 10), sub_nonneg.mpr ?_⟩
      rw [Int.cast_ofNat, mul_comm]
      exact (hx.no i hi).1.1
    exact hz
  · rename_i i
    split
    next hi =>
      refine ⟨_, (repNear p (opp i)).sub ((repQ p i).mul 25), sub_nonneg.mpr ?_⟩
      rw [Int.cast_ofNat, mul_comm]
      exact (hx.no i hi).1.2
    exact hz
  · rename_i s
    split
    next hs =>
      refine ⟨_, ((repInactive p s).mul 160000).sub h1, sub_nonneg.mpr ?_⟩
      rw [Int.cast_ofNat, mul_comm]
      exact GTZ.away hp.hc hp.hn s (fun i hi => hx.yes i (hs i hi))
    exact hz
  · rename_i i
    split
    next hi =>
      refine ⟨_, ((((repQ p i).mul 125).sub ((repNear p i).mul 25)).add
        ((repNear p (opp i)).mul 5)).sub (repQ p (opp i)), ?_⟩
      simp only [Int.cast_ofNat]
      linarith only [score_formula (squares p) i, (hx.no i hi).2]
    exact hz

/-- The first entry has dyadic lower bound 47/64. -/
def initial : Domain where
  lo i := if i = 0 then D else if i = 1 then 770048
    else if i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 then 0 else -D
  hi _ := D
  yes i := decide (i = 0 ∨ i = 1)
  no _ := false

theorem initial_holds {p : Vector20} (hp : Candidate p) : Holds initial p := by
  have hd : (0 : ℝ) ≤ D := by norm_num [D]
  constructor
  · intro i
    simp only [initial]
    split
    next h => rw [h, hp.hc.one, mul_one]
    split
    next h =>
      rw [h]
      norm_num [D]
      linarith only [hp.ho.lower]
    split
    next h =>
      rw [Int.cast_zero]
      apply mul_nonneg hd
      rcases h with rfl | rfl | rfl | rfl
      · exact hp.ho.row_sign.trans hp.ho.upper_row
      · exact hp.ho.row_sign
      · exact hp.ho.col_sign.trans hp.ho.left_col
      · exact hp.ho.col_sign
    simpa only [Int.cast_neg, mul_neg, mul_one] using
      mul_le_mul_of_nonneg_left (abs_le.mp (hp.hb i)).1 hd
  · intro i
    simpa only [initial, mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp (hp.hb i)).2 hd
  · intro i hi
    apply filter_large (q_bound hp) hp.hf
    simp only [initial, decide_eq_true_eq] at hi
    rcases hi with rfl | rfl
    · norm_num [squares, hp.hc.one]
    · unfold squares
      nlinarith only [hp.ho.lower]
  · intro i hi
    simp [initial] at hi

end GTZ.Cert
