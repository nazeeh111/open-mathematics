import Direct.RepeatCutAverage
import Direct.RepeatFilterSearch

/-!
# Searching on a face without the hidden tree

Keep the original rows, so their global stopping counts remain available
in the analysis. The search removes pinned coordinates from the permitted
set. Every pair entering it is still compatible with the pins.
-/

open Finset Direct.Repetition.Filter
namespace Direct.Repetition.Cut

variable {I R K : Type} [LinearOrder I] [Fintype I]
  [Field K] [LinearOrder K] {G : Rows I R} {S : Finset R} {F : Face I}
  {t : DT I} {q L k : ℕ} {δ : K}

def permit (G : Rows I R) (S : Finset R) (F : Face I) (δ : K) :=
  (allowed G (fun _ => (1 : K)) S (δ * S.card)).filter fun j => F j = none

def search (G : Rows I R) (S : Finset R) (F : Face I) (d : ℕ) (δ : K) :=
  optimize G (fun _ => (1 : K)) d (permit G S F δ) S

variable [IsStrictOrderedRing K]

theorem search_shape (G : Rows I R) (S : Finset R) (F : Face I) (d : ℕ) (δ : K) :
    Legal (permit G S F δ) d (search G S F d δ) ∧
      ∀ j ∈ (search G S F d δ).queries, F j = none := by
  have ok := (optimize_spec G (fun _ => (1 : K)) d (permit G S F δ) S).1
  exact ⟨ok,fun _ m => (mem_filter.mp (ok.2.2 m)).2⟩

/-- The optimal filtered batch uses at most 2L/δ candidate coordinates.
Its mean number of surviving pairs is bounded by the hidden score plus
one incidence allowance per level. -/
theorem search_bound (a : Compatible G S F) (ok : Correct G S t F) (pairs : S.Nonempty)
    (cap : ∀ p ∈ S, ways t (G p true) (G p false) ≤ q)
    (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L) (hδ : 0 < δ) (d : ℕ) :
    ((permit G S F δ).card : K) ≤ 2 * L / δ ∧
    score G (fun _ => (1 : K)) S (search G S F d δ) ≤
      (S.card : K) * q / 2^d + S.card * d * δ := by
  let w := fun _ : R => (1 : K)
  let A := allowed G w S (δ * S.card)
  let u := hidden t F d
  let v := Filter.prune G w A S u
  obtain ⟨fr,dep,free⟩ := hidden_shape t F d
  have pos : 0 < ∑ _p ∈ S, (1 : K) := by
    simpa [nsmul_eq_mul] using (Nat.cast_pos (α := K)).mpr (card_pos.mpr pairs)
  have cut := filter_batch G (fun _ => (1 : K)) (fun _ => zero_le_one)
    S pos hδ width u fr dep
  simp only [sum_const,nsmul_eq_mul,mul_one] at cut
  obtain ⟨fv,dv,qa,size,loss⟩ := cut
  have sub : v.queries ⊆ permit G S F δ := by
    intro j m
    have old := (mem_inter.mp ((prune_shape G w A S u).2.1 m)).1
    exact mem_filter.mpr ⟨qa m,free j old⟩
  have best := (optimize_spec G w d (permit G S F δ) S).2 v ⟨fv,dv,sub⟩
  exact ⟨(Nat.cast_le.mpr (card_le_card (filter_subset _ A))).trans size,
    (best.trans loss).trans (add_le_add (score_ways a ok cap d) le_rfl)⟩

/-- With d = 2k the fractional threshold is 2^(-k)/(4d). -/
def threshold (k : ℕ) : K := 1 / (2 : K)^k / 4 / ((k+k : ℕ) : K)

theorem threshold_pos (pos : 0 < k) : 0 < (threshold k : K) :=
  div_pos (div_pos (div_pos zero_lt_one (pow_pos zero_lt_two _)) (by norm_num))
    (Nat.cast_pos.mpr (Nat.add_pos_left pos _))

theorem contraction {m : K} (hm : 0 ≤ m) (pos : 0 < k) (enough : 4*q ≤ 2^k) :
    m * q / 2^(k+k) + m * ((k+k : ℕ) : K) * threshold k ≤ m / 2^k := by
  have hy : 0 < (2 : K)^k := pow_pos zero_lt_two _
  have hd : 0 < ((k+k : ℕ) : K) := Nat.cast_pos.mpr (Nat.add_pos_left pos _)
  have hq : (q : K) * 4 ≤ 2^k := by rw [mul_comm]; exact_mod_cast enough
  have first : m * q / (2 : K)^k ≤ m / 4 := by
    rw [div_le_div_iff₀ hy (by norm_num),mul_assoc]
    exact mul_le_mul_of_nonneg_left hq hm
  have low := div_le_div_of_nonneg_right first hy.le
  rw [div_div,div_div,mul_comm (4 : K),← div_div m,← pow_add] at low
  have cost : m * ((k+k : ℕ) : K) * threshold k = m / 2^k / 4 := by
    rw [threshold,mul_assoc,mul_div_cancel₀ _ hd.ne',← mul_div_assoc,← mul_div_assoc,mul_one]
  linarith only [low,cost,div_nonneg hm hy.le]

theorem search_contraction (a : Compatible G S F) (ok : Correct G S t F)
    (cap : ∀ p ∈ S, ways t (G p true) (G p false) ≤ q)
    (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L) (pos : 0 < k) (enough : 4*q ≤ 2^k) :
    score G (fun _ => (1 : K)) S (search G S F (k+k) (threshold k : K)) ≤
      (S.card : K) / 2^k := by
  by_cases pairs : S.Nonempty
  · exact (search_bound a ok pairs cap width (threshold_pos pos) (k+k)).2.trans
      (contraction (Nat.cast_nonneg _) pos enough)
  have best := (optimize_spec G (fun _ => (1 : K)) (k+k)
    (permit G S F (threshold k : K)) S).2 _ (legal_stop _ _)
  refine best.trans ?_
  simp [score,not_nonempty_iff_eq_empty.mp pairs]

end Direct.Repetition.Cut
