module

public section

-- source: problems/05-state-avoidance/lean/StateAvoidance.lean

namespace StateAvoidance

/-- The transition function is total, and words act from left to right. -/
def run (step : S → A → S) (s : S) (w : List A) : S :=
  w.foldl step s

def StronglyConnected (step : S → A → S) : Prop :=
  ∀ s t, ∃ w, run step s w = t

def Synchronizing (step : S → A → S) : Prop :=
  ∃ w t, ∀ s, run step s w = t

def Avoids (step : S → A → S) (q : S) (w : List A) : Prop :=
  ∀ s, run step s w ≠ q

/-- The original conjecture, with a finite alphabet and all three automaton conditions. -/
def Conjecture : Prop :=
  ∀ n m : Nat, 2 ≤ n → ∀ step : Fin n → Fin m → Fin n,
    StronglyConnected step → Synchronizing step →
    ∀ q, ∃ w, w.length ≤ 2 * n - 2 ∧ Avoids step q w

private theorem run_cons (step : S → A → S) (s : S) (a : A) (w : List A) :
    run step s (a :: w) = run step (step s a) w := rfl

/-- Each rejecting position of a shortest path has a different code. Equal
codes need only agree on which suffixes are accepted. -/
theorem shortestCodes {step : S → A → S} {goal : S → Prop}
    {code : S → Fin n}
    (same : ∀ s t, ¬ goal s → ¬ goal t → code s = code t →
      ∀ w, goal (run step s w) → goal (run step t w))
    {s : S} {w : List A}
    (accept : goal (run step s w))
    (shortest : ∀ v, goal (run step s v) → w.length ≤ v.length) :
    ∃ codes : List (Fin n), codes.Nodup ∧ codes.length = w.length ∧
      ∀ i (hi : i < codes.length), ∃ x v, ¬ goal x ∧ code x = codes[i] ∧
        goal (run step x v) ∧ v.length = w.length - i ∧
        ∀ u, goal (run step x u) → v.length ≤ u.length := by
  induction w generalizing s with
  | nil => exact ⟨[], by simp⟩
  | cons a w ih =>
    have reject : ¬ goal s := fun h => by
      have impossible := shortest [] h
      simp at impossible
    have tailShortest : ∀ v, goal (run step (step s a) v) → w.length ≤ v.length :=
      fun v h => Nat.le_of_succ_le_succ (shortest (a :: v) h)
    obtain ⟨codes, distinct, length, records⟩ := ih accept tailShortest
    have fresh : code s ∉ codes := by
      intro member
      obtain ⟨i, hi, hcode⟩ := List.mem_iff_getElem.mp member
      obtain ⟨x, v, hx, hc, hv, remaining, _⟩ := records i hi
      have impossible := shortest v (same x s hx reject (hc.trans hcode) v hv)
      simp at impossible
      omega
    refine ⟨code s :: codes, List.nodup_cons.mpr ⟨fresh, distinct⟩, by simp [length], ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨s, a :: w, reject, rfl, accept, by simp, shortest⟩
    | succ i =>
      obtain ⟨x, v, hx, he, hv, remaining, minPath⟩ := records i (by simpa using hi)
      exact ⟨x, v, hx, he, hv, by simpa using remaining, minPath⟩

theorem nodupLengthLe [BEq S] [LawfulBEq S]
    (codes available : List S) (distinct : codes.Nodup) (members : codes ⊆ available) :
    codes.length ≤ available.length := by
  induction codes generalizing available with
  | nil => simp
  | cons c codes ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    have headMember : c ∈ available := members (by simp)
    have tailMembers : codes ⊆ available.erase c := by
      intro x hx
      have different : x ≠ c := fun h => fresh (h ▸ hx)
      exact List.mem_erase_of_ne different |>.mpr (members (List.mem_cons_of_mem _ hx))
    have bound := ih (available.erase c) tailDistinct tailMembers
    rw [List.length_erase_of_mem headMember] at bound
    have positive := List.length_pos_of_mem headMember
    simp only [List.length_cons]
    omega

private theorem shortestWord {step : S → A → S} {goal : S → Prop} {s : S}
    (reachable : ∃ w, goal (run step s w)) :
    ∃ w, goal (run step s w) ∧ ∀ v, goal (run step s v) → w.length ≤ v.length := by
  classical
  obtain ⟨w, hw⟩ := reachable
  generalize h : w.length = k at *
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases shortest : ∀ v, goal (run step s v) → w.length ≤ v.length
    · exact ⟨w, hw, shortest⟩
    · have shorter : ∃ v, goal (run step s v) ∧ v.length < w.length := by
        apply Classical.byContradiction
        intro missing
        apply shortest
        intro v hv
        exact Nat.le_of_not_gt (fun hlt => missing ⟨v, hv, hlt⟩)
      obtain ⟨v, hv, short⟩ := shorter
      exact ih v.length (h ▸ short) v hv rfl

private theorem boundedWord {step : S → A → S} {goal : S → Prop}
    {code : S → Fin n}
    (same : ∀ s t, ¬ goal s → ¬ goal t → code s = code t →
      ∀ w, goal (run step s w) → goal (run step t w))
    (s : S) (reachable : ∃ w, goal (run step s w)) :
    ∃ w, w.length ≤ n ∧ goal (run step s w) := by
  obtain ⟨w, hw, shortest⟩ := shortestWord reachable
  obtain ⟨codes, distinct, length, _⟩ := shortestCodes same hw shortest
  have members : codes ⊆ List.finRange n := by
    intro x _
    apply List.mem_iff_getElem.mpr
    refine ⟨x.val, by simp, ?_⟩
    simp
  have bound := nodupLengthLe codes (List.finRange n) distinct members
  exact ⟨w, by simpa [length] using bound, hw⟩


def pairStep (step : S → A → S) (p : S × S) (a : A) : S × S :=
  (step p.1 a, step p.2 a)

theorem run_pair (step : S → A → S) (p : S × S) (w : List A) :
    run (pairStep step) p w = (run step p.1 w, run step p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (pairStep step p a)

def pairGoal (q : S) (p : S × S) : Prop :=
  p.1 ≠ q ∧ p.2 ≠ q

def pairCode [DecidableEq S] (q : S) (p : S × S) : S :=
  if p.1 = q then p.2 else p.1

theorem inPair {q : Fin n} {p : Fin n × Fin n} (reject : ¬ pairGoal q p)
    (x : Fin n) : (x = p.1 ∨ x = p.2) ↔ (x = q ∨ x = pairCode q p) := by
  by_cases h : p.1 = q
  · simp [pairCode, h]
  · have second : p.2 = q := by
      apply Classical.byContradiction
      intro h'
      exact reject ⟨h, h'⟩
    simp [pairCode, h, second, or_comm]

theorem samePairCode {step : Fin n → A → Fin n} (q : Fin n)
    (s t : Fin n × Fin n) (hs : ¬ pairGoal q s) (ht : ¬ pairGoal q t)
    (same : pairCode q s = pairCode q t) (w : List A)
    (success : pairGoal q (run (pairStep step) s w)) :
    pairGoal q (run (pairStep step) t w) := by
  rw [run_pair] at success ⊢
  have transfer (x : Fin n) (hx : x = t.1 ∨ x = t.2) : run step x w ≠ q := by
    have shared := (inPair ht x).mp hx
    rw [← same] at shared
    rcases (inPair hs x).mpr shared with rfl | rfl
    · exact success.1
    · exact success.2
  exact ⟨transfer _ (Or.inl rfl), transfer _ (Or.inr rfl)⟩

private theorem run_append (step : S → A → S) (s : S) (u v : List A) :
    run step s (u ++ v) = run step (run step s u) v :=
  List.foldl_append

/-- Any two states can simultaneously be sent away from a designated state in
at most n letters. The n rejecting images are the unordered pairs {q, x}. -/
theorem avoidFromTwo {step : Fin n → A → Fin n}
    (hn : 2 ≤ n) (connected : StronglyConnected step) (sync : Synchronizing step)
    (q x y : Fin n) :
    ∃ w, w.length ≤ n ∧ run step x w ≠ q ∧ run step y w ≠ q := by
  let target : Fin n := if q.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have different : target ≠ q := by
    intro equal
    have values := congrArg Fin.val equal
    by_cases zero : q.val = 0
    · simp [target, zero] at values
    · exact zero (by simpa [target, zero] using values.symm)
  obtain ⟨reset, t, all⟩ := sync
  obtain ⟨suffix, reaches⟩ := connected t target
  have reachable : ∃ w, pairGoal q (run (pairStep step) (x, y) w) := by
    refine ⟨reset ++ suffix, ?_⟩
    rw [run_pair]
    simp [pairGoal, run_append, all, reaches, different]
  obtain ⟨w, bound, good⟩ := boundedWord (samePairCode (step := step) q) (x, y) reachable
  rw [run_pair] at good
  exact ⟨w, bound, good⟩

/-- If a letter has image of size at most two, every state can be avoided in
at most 2n-2 letters. For n=2 the full state set already has size two. -/
theorem rankTwoLetter {step : Fin n → A → Fin n}
    (hn : 2 ≤ n) (connected : StronglyConnected step) (sync : Synchronizing step)
    (lowRank : ∃ a x y, ∀ s, step s a = x ∨ step s a = y)
    (q : Fin n) : ∃ w, w.length ≤ 2 * n - 2 ∧ Avoids step q w := by
  by_cases small : n = 2
  · subst n
    obtain ⟨w, bound, zero, one⟩ := avoidFromTwo hn connected sync q 0 1
    refine ⟨w, by omega, ?_⟩
    intro s
    have cases : s = 0 ∨ s = 1 := by
      have range := s.isLt
      by_cases h : s.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (show s.val = 1 by omega))
    rcases cases with rfl | rfl
    · exact zero
    · exact one
  · obtain ⟨a, x, y, image⟩ := lowRank
    obtain ⟨w, bound, left, right⟩ := avoidFromTwo hn connected sync q x y
    refine ⟨a :: w, by simp only [List.length_cons]; omega, ?_⟩
    intro s
    rw [run_cons]
    rcases image s with h | h
    · simpa [h] using left
    · simpa [h] using right

end StateAvoidance

-- source: problems/05-state-avoidance/resolution/lean/BitWitness.lean

namespace BitWitness

/-- The high bit of the residue modulo sixteen. -/
def high (coefficient x offset : Nat) : Prop :=
  8 ≤ (coefficient * x + offset) % 16

private theorem flip {coefficient step x offset : Nat}
    (h : coefficient * step = 8) :
    high coefficient (x + step) offset ↔ ¬ high coefficient x offset := by
  unfold high
  rw [Nat.mul_add, h]
  have hsum : coefficient * x + 8 + offset = coefficient * x + offset + 8 :=
    Nat.add_right_comm _ _ _
  rw [hsum, ← Nat.mod_add_mod (coefficient * x + offset) 16 8]
  have check : ∀ a : Fin 16, 8 ≤ (a.val + 8) % 16 ↔ ¬ 8 ≤ a.val := by decide
  exact check ⟨_, Nat.mod_lt _ (by decide)⟩

private theorem stable {coefficient step x offset : Nat}
    (h : 16 ∣ coefficient * step) :
    high coefficient (x + step) offset ↔ high coefficient x offset := by
  obtain ⟨multiple, hm⟩ := h
  unfold high
  rw [Nat.mul_add, hm]
  have hsum : coefficient * x + 16 * multiple + offset =
      coefficient * x + offset + 16 * multiple := Nat.add_right_comm _ _ _
  rw [hsum, Nat.add_mul_mod_self_left]

private theorem stableChoice {coefficient step x offset increment : Nat}
    (h : 16 ∣ coefficient * step)
    (choice : increment = 0 ∨ increment = step) :
    high coefficient (x + increment) offset ↔ high coefficient x offset := by
  rcases choice with (rfl | rfl)
  · rw [Nat.add_zero]
  · exact stable h

private theorem upperOfChoice {a b : Nat} (choice : a = 0 ∨ a = b) :
    a ≤ b := by
  rcases choice with (rfl | rfl)
  · exact Nat.zero_le _
  · exact Nat.le_refl _

private theorem indexCases (i : Nat) (hi : i < 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with (h | h)
  · exact Or.inr (Or.inr (Or.inr h))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with (h | h)
  · exact Or.inr (Or.inr (Or.inl h))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with (h | h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))

private theorem choose {coefficient step x offset : Nat}
    (h : coefficient * step = 8) (want : Bool) :
    ∃ increment, (increment = 0 ∨ increment = step) ∧
      (high coefficient (x + increment) offset ↔ want = true) := by
  change ∃ increment, (increment = 0 ∨ increment = step) ∧
      (high coefficient (x + increment) offset ↔ want = true)
  letI : Decidable (high coefficient x offset) :=
    Nat.decLe 8 ((coefficient * x + offset) % 16)
  by_cases hx : high coefficient x offset
  · cases want
    · refine ⟨step, Or.inr rfl, ?_⟩
      exact ⟨fun hh => False.elim ((flip h).mp hh hx),
        fun hw => Bool.noConfusion hw⟩
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [Nat.add_zero]
      exact ⟨fun _ => rfl, fun _ => hx⟩
  · cases want
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [Nat.add_zero]
      exact ⟨fun hh => False.elim (hx hh), fun hw => Bool.noConfusion hw⟩
    · refine ⟨step, Or.inr rfl, ?_⟩
      exact ⟨fun _ => rfl, fun _ => (flip h).mpr hx⟩

/-- Four affine reads with respective coefficients one, two, four and eight
can be assigned arbitrary high bits in every interval of sixteen integers. -/
theorem control (start : Nat) (offset : Nat → Nat) (want : Nat → Bool) :
    ∃ x, start ≤ x ∧ x < start + 16 ∧
      ∀ i, i < 4 → (high (2 ^ i) x (offset i) ↔ want i = true) := by
  obtain ⟨d₃, hd₃, bit₃⟩ := choose (x := start) (offset := offset 3)
    (show 8 * 1 = 8 by rfl) (want 3)
  obtain ⟨d₂, hd₂, bit₂⟩ := choose (x := start + d₃) (offset := offset 2)
    (show 4 * 2 = 8 by rfl) (want 2)
  obtain ⟨d₁, hd₁, bit₁⟩ := choose (x := start + d₃ + d₂) (offset := offset 1)
    (show 2 * 4 = 8 by rfl) (want 1)
  obtain ⟨d₀, hd₀, bit₀⟩ := choose (x := start + d₃ + d₂ + d₁)
    (offset := offset 0) (show 1 * 8 = 8 by rfl) (want 0)
  refine ⟨start + d₃ + d₂ + d₁ + d₀, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_add_right start d₃)
      (Nat.le_trans (Nat.le_add_right _ d₂)
        (Nat.le_trans (Nat.le_add_right _ d₁) (Nat.le_add_right _ d₀)))
  · have le15 : start + d₃ + d₂ + d₁ + d₀ ≤ start + 1 + 2 + 4 + 8 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (upperOfChoice hd₃) start) (upperOfChoice hd₂))
        (upperOfChoice hd₁)) (upperOfChoice hd₀)
    exact Nat.lt_of_le_of_lt le15 (Nat.lt_succ_self _)
  intro i hi
  have cases_i := indexCases i hi
  rcases cases_i with (rfl | rfl | rfl | rfl)
  · exact bit₀
  · exact (stableChoice (show 16 ∣ 2 * 8 by decide) hd₀).trans bit₁
  · exact (stableChoice (show 16 ∣ 4 * 8 by decide) hd₀).trans
      ((stableChoice (show 16 ∣ 4 * 4 by decide) hd₁).trans bit₂)
  · exact (stableChoice (show 16 ∣ 8 * 8 by decide) hd₀).trans
      ((stableChoice (show 16 ∣ 8 * 4 by decide) hd₁).trans
        ((stableChoice (show 16 ∣ 8 * 2 by decide) hd₂).trans bit₃))

/-- In a history with up to four queries, each earlier read can be high
and the final read low on the same witness. -/
theorem earlierHighFinalLow (start last : Nat) (hlast : last < 4)
    (offset : Nat → Nat) :
    ∃ x, start ≤ x ∧ x < start + 16 ∧
      (∀ i, i < last → 8 ≤ (2 ^ i * x + offset i) % 16) ∧
      (2 ^ last * x + offset last) % 16 < 8 := by
  obtain ⟨x, hstart, hlength, hall⟩ := control start offset (fun i => decide (i < last))
  refine ⟨x, hstart, hlength, ?_, ?_⟩
  · intro i hi
    apply (hall i (Nat.lt_trans hi hlast)).mpr
    exact decide_eq_true hi
  · have h := (hall last hlast).mp
    have hn : ¬ high (2 ^ last) x (offset last) := by
      intro hh
      exact (Nat.lt_irrefl last) (of_decide_eq_true (h hh))
    exact Nat.lt_of_not_ge hn

/-- Reducing the affine query modulo the outer-anchor count does not change
the controlled high bit of its residue modulo sixteen. -/
theorem earlierHighFinalLowMod512 (start last : Nat) (hlast : last < 4)
    (offset : Nat → Nat) :
    ∃ x, start ≤ x ∧ x < start + 16 ∧
      (∀ i, i < last → 8 ≤ ((2 ^ i * x + offset i) % 512) % 16) ∧
      ((2 ^ last * x + offset last) % 512) % 16 < 8 := by
  obtain ⟨x, hx₀, hx₁, hprior, hlastbit⟩ := earlierHighFinalLow start last hlast offset
  refine ⟨x, hx₀, hx₁, ?_, ?_⟩
  · intro i hi
    rw [Nat.mod_mod_of_dvd _ (show 16 ∣ 512 by decide)]
    exact hprior i hi
  · rw [Nat.mod_mod_of_dvd _ (show 16 ∣ 512 by decide)]
    exact hlastbit

end BitWitness

-- source: problems/05-state-avoidance/resolution/lean/BranchInterval.lean

namespace BranchInterval

private def Uniform (lo L stride offset cut : Nat) : Prop :=
  (∀ x, lo ≤ x → x < lo + L → (stride * x + offset) % 512 < cut) ∨
  (∀ x, lo ≤ x → x < lo + L → cut ≤ (stride * x + offset) % 512)

private theorem mixed {lo L stride offset cut : Nat}
    (h : ¬ Uniform lo L stride offset cut) :
    (∃ x, lo ≤ x ∧ x < lo + L ∧ cut ≤ (stride*x+offset)%512) ∧
    (∃ y, lo ≤ y ∧ y < lo + L ∧ (stride*y+offset)%512 < cut) := by
  unfold Uniform at h
  simp only [not_or, Classical.not_forall, not_imp, Nat.not_lt, Nat.not_le] at h
  obtain ⟨⟨x, hx, hx', hv⟩, ⟨y, hy, hy', hw⟩⟩ := h
  exact ⟨⟨x, hx, hx', hv⟩, ⟨y, hy, hy', hw⟩⟩

set_option maxHeartbeats 0 in
 theorem uniformChunk (start L stride offset cut : Nat)
    (hL : 0 < L) (hstride : stride = 1 ∨ stride = 2 ∨ stride = 4)
    (hspan : 3 * L * stride ≤ 512) :
    ∃ lo, start ≤ lo ∧ lo + L ≤ start + 3 * L ∧
      ((∀ x, lo ≤ x → x < lo+L → (stride*x+offset)%512 < cut) ∨
       (∀ x, lo ≤ x → x < lo+L → cut ≤ (stride*x+offset)%512)) := by
  classical
  by_cases h0 : Uniform start L stride offset cut
  · exact ⟨start, by omega, by omega, h0⟩
  by_cases h1 : Uniform (start+L) L stride offset cut
  · exact ⟨start+L, by omega, by omega, h1⟩
  by_cases h2 : Uniform (start+2*L) L stride offset cut
  · exact ⟨start+2*L, by omega, by omega, h2⟩
  obtain ⟨⟨x0, hx0, hx0', hv0⟩, ⟨y0, hy0, hy0', hw0⟩⟩ := mixed h0
  obtain ⟨⟨x1, hx1, hx1', hv1⟩, ⟨y1, hy1, hy1', hw1⟩⟩ := mixed h1
  obtain ⟨⟨x2, hx2, hx2', hv2⟩, ⟨y2, hy2, hy2', hw2⟩⟩ := mixed h2
  rcases hstride with rfl | rfl | rfl
  · have hb : 3 * L * 1 ≤ 512 := hspan
    have hx0q : (1 * x0 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * x0 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy0q : (1 * y0 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * y0 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx1q : (1 * x1 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * x1 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy1q : (1 * y1 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * y1 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx2q : (1 * x2 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * x2 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy2q : (1 * y2 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * y2 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    rcases hx0q with hx0q | hx0q <;>
      rcases hy0q with hy0q | hy0q <;>
      rcases hx1q with hx1q | hx1q <;>
      rcases hy1q with hy1q | hy1q <;>
      rcases hx2q with hx2q | hx2q <;>
      rcases hy2q with hy2q | hy2q <;> omega
  · have hb : 3 * L * 2 ≤ 512 := hspan
    have hx0q : (2 * x0 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * x0 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy0q : (2 * y0 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * y0 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx1q : (2 * x1 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * x1 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy1q : (2 * y1 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * y1 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx2q : (2 * x2 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * x2 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy2q : (2 * y2 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * y2 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    rcases hx0q with hx0q | hx0q <;>
      rcases hy0q with hy0q | hy0q <;>
      rcases hx1q with hx1q | hx1q <;>
      rcases hy1q with hy1q | hy1q <;>
      rcases hx2q with hx2q | hx2q <;>
      rcases hy2q with hy2q | hy2q <;> omega
  · have hb : 3 * L * 4 ≤ 512 := hspan
    have hx0q : (4 * x0 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * x0 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy0q : (4 * y0 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * y0 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx1q : (4 * x1 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * x1 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy1q : (4 * y1 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * y1 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx2q : (4 * x2 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * x2 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy2q : (4 * y2 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * y2 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    rcases hx0q with hx0q | hx0q <;>
      rcases hy0q with hy0q | hy0q <;>
      rcases hx1q with hx1q | hx1q <;>
      rcases hy1q with hy1q | hy1q <;>
      rcases hx2q with hx2q | hx2q <;>
      rcases hy2q with hy2q | hy2q <;> omega

end BranchInterval

-- source: problems/05-state-avoidance/resolution/lean/Automaton.lean

namespace StateAvoidance.Counterexample

abbrev registerSize : Nat := 10240
abbrev tapeWidth : Nat := 512
abbrev gatePhase : Nat := 9216

abbrev Phase := Fin registerSize

inductive State where
  | q
  | outer (phase : Phase)
  | guard (phase : Phase)
  deriving DecidableEq

inductive Letter where
  | a
  | b
  deriving DecidableEq

theorem registerSize_pos : 0 < registerSize := Nat.succ_pos 10239

theorem phase_lt (i : Nat) : i % registerSize < registerSize :=
  Nat.mod_lt i registerSize_pos

def phase (i : Nat) : Phase :=
  ⟨i % registerSize, phase_lt i⟩

def outerAt (i : Nat) : State := State.outer (phase i)
def guardAt (i : Nat) : State := State.guard (phase i)

def clockBy (k : Nat) : State → State :=
  fun s => s.casesOn (motive := fun _ => State) State.q
    (fun i => outerAt (i.val + k)) (fun i => guardAt (i.val + k))

def gate : State → State :=
  fun s => s.casesOn (motive := fun _ => State) (guardAt 0)
    (fun i =>
      if gatePhase ≤ i.val ∧ i.val < gatePhase + tapeWidth then
        let j := i.val - gatePhase
        if j % 16 < 8 then State.q else outerAt ((2 * j) % tapeWidth)
      else outerAt (i.val % tapeWidth))
    (fun i => if i.val = gatePhase then outerAt 0 else State.q)

def step (s : State) (letter : Letter) : State :=
  if letter = Letter.a then gate s else clockBy 1 s

def clockWord (k : Nat) : List Letter := List.replicate k .b

def blockWord (k : Nat) : List Letter := clockWord k ++ [.a]

def block (k : Nat) (s : State) : State := gate (clockBy k s)

theorem runAppend (s : State) (u v : List Letter) :
    run step s (u ++ v) = run step (run step s u) v :=
  List.foldl_append

private theorem phaseVal (i : Phase) : phase i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem clockZero (s : State) : clockBy 0 s = s := by
  cases s <;> simp [clockBy, outerAt, guardAt, phaseVal]

private theorem phaseAdd (i j k : Nat) :
    phase ((phase (i + j)).val + k) = phase (i + (j + k)) := by
  apply Fin.ext
  change ((i + j) % registerSize + k) % registerSize = (i + (j + k)) % registerSize
  rw [Nat.mod_add_mod]
  rw [Nat.add_assoc]

theorem clockAdd (j k : Nat) (s : State) :
    clockBy k (clockBy j s) = clockBy (j + k) s := by
  cases s with
  | q => rfl
  | outer i =>
    change State.outer (phase ((phase (i.val + j)).val + k)) = State.outer (phase (i.val + (j + k)))
    rw [phaseAdd]
  | guard i =>
    change State.guard (phase ((phase (i.val + j)).val + k)) = State.guard (phase (i.val + (j + k)))
    rw [phaseAdd]

theorem runClock (s : State) (k : Nat) : run step s (clockWord k) = clockBy k s := by
  induction k generalizing s with
  | zero => exact (clockZero s).symm
  | succ k ih =>
    change run step (clockBy 1 s) (clockWord k) = clockBy (k + 1) s
    rw [ih, clockAdd, Nat.add_comm 1 k]

theorem runBlock (s : State) (k : Nat) : run step s (blockWord k) = block k s := by
  rw [blockWord, runAppend, runClock]
  rfl

private def distanceTo (i : Phase) (j : Phase) : Nat :=
  (registerSize - i.val) + j.val

private theorem reachPhase (i j : Phase) :
    phase (i.val + distanceTo i j) = j := by
  have h : i.val + distanceTo i j = registerSize + j.val := by
    unfold distanceTo
    have hi := i.isLt
    omega
  rw [h]
  apply Fin.ext
  change (registerSize + j.val) % registerSize = j.val
  rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem outerClockReach (i j : Phase) :
    run step (.outer i) (clockWord (distanceTo i j)) = .outer j := by
  rw [runClock]
  change State.outer (phase (i.val + distanceTo i j)) = State.outer j
  rw [reachPhase]

private theorem guardClockReach (i j : Phase) :
    run step (.guard i) (clockWord (distanceTo i j)) = .guard j := by
  rw [runClock]
  change State.guard (phase (i.val + distanceTo i j)) = State.guard j
  rw [reachPhase]

private theorem reachesQ : ∀ s : State, ∃ w, run step s w = .q := by
  intro s
  cases s with
  | q => exact ⟨[], rfl⟩
  | outer i =>
    refine ⟨clockWord (distanceTo i (phase gatePhase)) ++ [.a], ?_⟩
    rw [runAppend, outerClockReach]
    decide
  | guard i =>
    refine ⟨clockWord (distanceTo i (phase 0)) ++ [.a], ?_⟩
    rw [runAppend, guardClockReach]
    decide

private theorem qReaches : ∀ s : State, ∃ w, run step .q w = s := by
  intro s
  cases s with
  | q => exact ⟨[], rfl⟩
  | outer i =>
    refine ⟨([.a] ++ blockWord gatePhase) ++ clockWord (distanceTo (phase 0) i), ?_⟩
    rw [runAppend, runAppend, runBlock]
    change run step (block gatePhase (guardAt 0)) (clockWord (distanceTo (phase 0) i)) = .outer i
    change run step (.outer (phase 0)) (clockWord (distanceTo (phase 0) i)) = .outer i
    exact outerClockReach _ _
  | guard i =>
    refine ⟨[.a] ++ clockWord (distanceTo (phase 0) i), ?_⟩
    rw [runAppend]
    exact guardClockReach _ _

theorem stronglyConnected : StronglyConnected step := by
  intro s t
  obtain ⟨u, hu⟩ := reachesQ s
  obtain ⟨v, hv⟩ := qReaches t
  exact ⟨u ++ v, by rw [runAppend, hu, hv]⟩

def B : State → State := block gatePhase
def C : State → State := block (gatePhase + 1)

def core (s : State) : Prop := s = .q ∨ s = guardAt 0 ∨ s = outerAt 0

def gateImage (s : State) : Prop :=
  s = .q ∨ s = guardAt 0 ∨ ∃ j : Fin tapeWidth, s = outerAt j.val

theorem gateImageOf (s : State) : gateImage (gate s) := by
  have widthPositive : 0 < tapeWidth := by decide
  cases s with
  | q => exact Or.inr (Or.inl rfl)
  | guard i =>
    simp only [gate]
    split
    · exact Or.inr (Or.inr ⟨⟨0, widthPositive⟩, rfl⟩)
    · exact Or.inl rfl
  | outer i =>
    simp only [gate]
    split
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨⟨(2 * (i.val - gatePhase)) % tapeWidth,
          Nat.mod_lt _ widthPositive⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val % tapeWidth, Nat.mod_lt _ widthPositive⟩, rfl⟩)

private def drain (s : State) : State := B (B (B (B (B s))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem drainTape : ∀ j : Fin tapeWidth, core (drain (outerAt j.val)) := by
  unfold core
  change ∀ j : Fin 512, drain (outerAt j.val) = State.q ∨
    drain (outerAt j.val) = guardAt 0 ∨ drain (outerAt j.val) = outerAt 0
  decide

private theorem drainGate (s : State) : core (drain (gate s)) := by
  rcases gateImageOf s with h | h | ⟨j, h⟩
  · rw [h]
    change drain .q = .q ∨ drain .q = guardAt 0 ∨ drain .q = outerAt 0
    decide
  · rw [h]
    change drain (guardAt 0) = .q ∨ drain (guardAt 0) = guardAt 0 ∨ drain (guardAt 0) = outerAt 0
    decide
  · rw [h]
    exact drainTape j

private theorem finishCore {s : State} (hs : core s) : C (B (C s)) = .q := by
  rcases hs with rfl | rfl | rfl <;> decide

def resetWord : List Letter :=
  [.a] ++ blockWord gatePhase ++ blockWord gatePhase ++ blockWord gatePhase ++
  blockWord gatePhase ++ blockWord gatePhase ++ blockWord (gatePhase + 1) ++
  blockWord gatePhase ++ blockWord (gatePhase + 1)

theorem resetToQ (s : State) : run step s resetWord = .q := by
  unfold resetWord
  simp only [runAppend, runBlock]
  change C (B (C (drain (gate s)))) = .q
  exact finishCore (drainGate s)

theorem synchronizing : Synchronizing step := ⟨resetWord, .q, resetToQ⟩

end StateAvoidance.Counterexample

-- source: problems/05-state-avoidance/resolution/lean/AutomatonWord.lean

namespace StateAvoidance.Counterexample

/-- A schedule of clock counts before gates, followed by a clock-only suffix. -/
def scheduleWord (windows : List Nat) (tail : Nat) : List Letter :=
  windows.flatMap blockWord ++ clockWord tail

theorem wordSchedule (word : List Letter) :
    ∃ windows tail, word = scheduleWord windows tail := by
  induction word with
  | nil => exact ⟨[], 0, rfl⟩
  | cons l w ih =>
    obtain ⟨windows, tail, hw⟩ := ih
    cases l with
    | a =>
      refine ⟨0 :: windows, tail, ?_⟩
      simpa only [scheduleWord, List.flatMap_cons, blockWord, List.append_assoc,
        clockWord, List.replicate_zero, List.nil_append, List.cons_append] using
        congrArg (List.cons Letter.a) hw
    | b =>
      cases windows with
      | nil =>
        refine ⟨[], tail + 1, ?_⟩
        simpa only [scheduleWord, List.flatMap_nil, List.nil_append, clockWord,
          List.replicate_succ] using congrArg (List.cons Letter.b) hw
      | cons k windows =>
        refine ⟨(k + 1) :: windows, tail, ?_⟩
        simpa only [scheduleWord, List.flatMap_cons, blockWord, List.append_assoc,
          clockWord, List.replicate_succ, List.cons_append] using
          congrArg (List.cons Letter.b) hw

theorem clockMod (s : State) (k : Nat) : clockBy (k % registerSize) s = clockBy k s := by
  cases s with
  | q => rfl
  | outer i =>
    apply congrArg State.outer
    apply Fin.ext
    exact Nat.add_mod_mod _ _ _
  | guard i =>
    apply congrArg State.guard
    apply Fin.ext
    exact Nat.add_mod_mod _ _ _

theorem blockMod (s : State) (k : Nat) : block (k % registerSize) s = block k s := by
  simp only [block, clockMod]

theorem clockByPreservesQ (s : State) (k : Nat) :
    clockBy k s = .q ↔ s = .q := by
  cases s <;> simp [clockBy, outerAt, guardAt]

theorem trailingClockPreservesQ (s : State) (k : Nat) :
    run step s (clockWord k) = .q ↔ s = .q := by
  rw [runClock]
  exact clockByPreservesQ s k

private theorem clockSurjective (k : Nat) (t : State) : ∃ s, clockBy k s = t := by
  refine ⟨clockBy (registerSize - k % registerSize) t, ?_⟩
  rw [← clockMod _ k, clockAdd]
  have h : registerSize - k % registerSize + k % registerSize = registerSize := by
    have lt : k % registerSize < registerSize := Nat.mod_lt _ (by decide)
    omega
  rw [h, ← clockMod t registerSize, Nat.mod_self, clockZero]

private theorem gateOntoImage {t : State} (ht : gateImage t) : ∃ s, gate s = t := by
  rcases ht with rfl | rfl | ⟨j, rfl⟩
  · exact ⟨guardAt 0, by decide⟩
  · exact ⟨.q, rfl⟩
  · refine ⟨outerAt j.val, ?_⟩
    have bound : j.val < 512 := j.isLt
    have boundReg : j.val < registerSize := by
      change j.val < 10240
      omega
    have notSpecial : ¬ (gatePhase ≤ j.val ∧ j.val < gatePhase + tapeWidth) := by
      change ¬ (9216 ≤ j.val ∧ j.val < 9216 + 512)
      omega
    have ph : (phase j.val).val = j.val := Nat.mod_eq_of_lt boundReg
    change gate (State.outer (phase j.val)) = outerAt j.val
    simp only [gate, ph, notSpecial, ite_false, Nat.mod_eq_of_lt j.isLt]

theorem firstGateImage (k : Nat) (t : State) :
    (∃ s, run step s (blockWord k) = t) ↔ gateImage t := by
  constructor
  · rintro ⟨s, hs⟩
    rw [runBlock] at hs
    rw [← hs]
    exact gateImageOf _
  · intro ht
    obtain ⟨s, hs⟩ := gateOntoImage ht
    obtain ⟨u, hu⟩ := clockSurjective k s
    exact ⟨u, by rw [runBlock, block, hu, hs]⟩

def expensive (k : Nat) : Bool :=
  decide (8705 ≤ k % registerSize ∧ k % registerSize ≤ 9727)

theorem lengthSchedule (windows : List Nat) (tail : Nat) :
    (scheduleWord windows tail).length = (windows.map (· + 1)).sum + tail := by
  simp only [scheduleWord, List.length_append, clockWord, List.length_replicate]
  congr 1
  induction windows with
  | nil => rfl
  | cons k ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih,
      blockWord, clockWord, List.length_replicate, List.length_cons, List.length_nil]

private theorem windowsCost (windows : List Nat) :
    8706 * windows.countP expensive ≤ (windows.map (· + 1)).sum := by
  induction windows with
  | nil => decide
  | cons k ws ih =>
    by_cases he : expensive k = true
    · have phaseLower : 8705 ≤ k % registerSize := (of_decide_eq_true he).1
      have rawLower : k % registerSize ≤ k := Nat.mod_le _ _
      simp [List.countP_cons, he]
      omega
    · simp [List.countP_cons, he]
      omega

theorem expenseBound (windows : List Nat) (short : (windows.map (· + 1)).sum ≤ 40960) :
    windows.countP expensive ≤ 4 := by
  have cost := windowsCost windows
  omega

theorem atMostFourExpensive (windows : List Nat) (tail : Nat)
    (short : (scheduleWord windows tail).length ≤ 40960) :
    windows.countP expensive ≤ 4 := by
  rw [lengthSchedule] at short
  exact expenseBound windows (by omega)

theorem atMostFourOfShorter (initial : Nat) (windows : List Nat) (tail : Nat)
    (short : (blockWord initial ++ scheduleWord windows tail).length < 43531) :
    windows.countP expensive ≤ 4 := by
  have cost := windowsCost windows
  simp only [List.length_append, lengthSchedule, blockWord, clockWord,
    List.length_replicate, List.length_cons, List.length_nil] at short
  omega

end StateAvoidance.Counterexample

-- source: problems/05-state-avoidance/resolution/lean/AutomatonFin.lean

namespace StateAvoidance.Counterexample

/-- The target has index zero, followed by the outer and guard registers. -/
def encodeState : State → Fin 20481
  | .q => 0
  | .outer i => ⟨i.val + 1, by
      have lt : i.val < 10240 := i.isLt
      omega⟩
  | .guard i => ⟨i.val + 10241, by
      have lt : i.val < 10240 := i.isLt
      omega⟩

def decodeState (i : Fin 20481) : State :=
  if zero : i.val = 0 then .q
  else if outer : i.val ≤ 10240 then .outer ⟨i.val - 1, by
    change i.val - 1 < 10240
    omega⟩
  else .guard ⟨i.val - 10241, by
    change i.val - 10241 < 10240
    have lt := i.isLt
    omega⟩

theorem decodeEncodeState (s : State) : decodeState (encodeState s) = s := by
  cases s with
  | q => rfl
  | outer i =>
    have lt : i.val < 10240 := i.isLt
    have small : i.val + 1 ≤ 10240 := by omega
    simp only [encodeState, decodeState, Nat.add_one_ne_zero, dite_false, small, dite_true,
      Nat.add_sub_cancel]
  | guard i =>
    have notSmall : ¬ i.val + 10241 ≤ 10240 := by omega
    have nonzero : i.val + 10241 ≠ 0 := by omega
    simp only [encodeState, decodeState, nonzero, notSmall, dite_false, Nat.add_sub_cancel]

theorem encodeDecodeState (i : Fin 20481) : encodeState (decodeState i) = i := by
  unfold decodeState
  split
  · apply Fin.ext
    change 0 = i.val
    symm
    assumption
  · split
    · apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    · apply Fin.ext
      change i.val - 10241 + 10241 = i.val
      omega

def encodeLetter : Letter → Fin 2
  | .a => 0
  | .b => 1

def decodeLetter (l : Fin 2) : Letter :=
  if l = 0 then .a else .b

theorem decodeEncodeLetter (l : Letter) : decodeLetter (encodeLetter l) = l := by
  cases l <;> decide

private theorem encodedWordDecodes (w : List Letter) :
    (w.map encodeLetter).map decodeLetter = w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [List.map_cons, decodeEncodeLetter, ih]

/-- The same total transition table on the domains used in the conjecture. -/
def stepFin (s : Fin 20481) (l : Fin 2) : Fin 20481 :=
  encodeState (step (decodeState s) (decodeLetter l))

theorem decodeRun (s : Fin 20481) (w : List (Fin 2)) :
    decodeState (run stepFin s w) = run step (decodeState s) (w.map decodeLetter) := by
  induction w generalizing s with
  | nil => rfl
  | cons l w ih =>
    change decodeState (run stepFin (stepFin s l) w) =
      run step (step (decodeState s) (decodeLetter l)) (w.map decodeLetter)
    rw [ih, stepFin, decodeEncodeState]

theorem stronglyConnectedFin : StronglyConnected stepFin := by
  intro s t
  obtain ⟨w, hw⟩ := stronglyConnected (decodeState s) (decodeState t)
  refine ⟨w.map encodeLetter, ?_⟩
  have h := decodeRun s (w.map encodeLetter)
  rw [encodedWordDecodes, hw] at h
  have encoded := congrArg encodeState h
  simpa only [encodeDecodeState] using encoded

theorem encodeState_q : encodeState State.q = 0 := by
  unfold encodeState
  rfl

theorem synchronizingFin : Synchronizing stepFin := by
  refine ⟨resetWord.map encodeLetter, 0, ?_⟩
  intro s
  have h := decodeRun s (resetWord.map encodeLetter)
  rw [encodedWordDecodes, resetToQ] at h
  have encoded := congrArg encodeState h
  simpa only [encodeDecodeState, encodeState_q] using encoded

theorem noShortAvoiderFin
    (lower : ∀ w : List Letter, w.length ≤ 40960 → ¬ Avoids step .q w)
    (w : List (Fin 2)) (short : w.length ≤ 40960) :
    ¬ Avoids stepFin 0 w := by
  intro avoid
  apply lower (w.map decodeLetter) (by simpa using short)
  intro s hits
  apply avoid (encodeState s)
  have h := decodeRun (encodeState s) w
  rw [decodeEncodeState, hits] at h
  have encoded := congrArg encodeState h
  simpa only [encodeDecodeState, encodeState_q] using encoded

theorem refutesConjecture
    (lower : ∀ w : List Letter, w.length ≤ 40960 → ¬ Avoids step .q w) :
    ¬ StateAvoidance.Conjecture := by
  intro conjecture
  obtain ⟨w, short, avoids⟩ := conjecture 20481 2 (by decide) stepFin
    stronglyConnectedFin synchronizingFin 0
  exact noShortAvoiderFin lower w short avoids

end StateAvoidance.Counterexample

-- source: problems/05-state-avoidance/resolution/lean/GateAction.lean

set_option maxRecDepth 1500
set_option maxHeartbeats 1500000

namespace StateAvoidance.Counterexample

/-- The only positions of an outer anchor that can read the exceptional tape. -/
def InWindow (k i : Nat) : Prop := 9216 ≤ k % 10240 + i ∧ k % 10240 + i < 9728

theorem gateMiss (k i : Nat) (hi : i < 512) (hm : ¬InWindow k i) :
    block k (outerAt i) = outerAt ((i+k)%512) := by
  have hi' : i % 10240 = i := Nat.mod_eq_of_lt (by omega)
  simp only [block.eq_def, clockBy.eq_def, gate.eq_def, outerAt.eq_def, phase.eq_def]
  rw [hi']
  unfold registerSize gatePhase tapeWidth InWindow at *
  split
  · rename_i h
    omega
  · congr 2 <;> omega

theorem gateHitLow (k i : Nat) (hi : i < 512) (hm : InWindow k i)
    (bit : (i+k)%16 < 8) :
    block k (outerAt i) = .q := by
  have hi' : i % 10240 = i := Nat.mod_eq_of_lt (by omega)
  simp only [block.eq_def, clockBy.eq_def, gate.eq_def, outerAt.eq_def, phase.eq_def]
  rw [hi']
  unfold registerSize gatePhase tapeWidth InWindow at *
  split
  · split <;> first | rfl | omega
  · omega

theorem gateHitHigh (k i : Nat) (hi : i < 512) (hm : InWindow k i)
    (bit : 8 ≤ (i+k)%16) :
    block k (outerAt i) = outerAt ((2*(i+k))%512) := by
  have hi' : i % 10240 = i := Nat.mod_eq_of_lt (by omega)
  simp only [block.eq_def, clockBy.eq_def, gate.eq_def, outerAt.eq_def, phase.eq_def]
  rw [hi']
  unfold registerSize gatePhase tapeWidth InWindow at *
  split
  · split
    · omega
    · rename_i h
      have heq : (2 * ((i+k)%10240 - 9216))%512 = (2*(i+k))%512 := by omega
      exact congrArg outerAt heq
  · omega

theorem gateCheap (k i : Nat) (hi : i < 512)
    (hc : ¬(8705 ≤ k % 10240 ∧ k % 10240 ≤ 9727)) :
    block k (outerAt i) = outerAt ((i+k)%512) := by
  apply gateMiss _ _ hi
  unfold InWindow
  omega

theorem gateActiveLow (k i : Nat) (hi : i < 512) (hk : k%10240 = 9216)
    (bit : (i+k)%16 < 8) : block k (outerAt i) = .q := by
  apply gateHitLow _ _ hi _ bit
  unfold InWindow
  omega

end StateAvoidance.Counterexample

-- source: problems/05-state-avoidance/resolution/lean/Shelter.lean

namespace StateAvoidance.Counterexample

private def shelterLength (count : Nat) : Nat :=
  match count with
  | 0 => 432
  | 1 => 144
  | 2 => 48
  | _ => 16

private theorem shelterBounds (e : Nat) : 16 ≤ shelterLength e := by
  cases e with
  | zero => decide
  | succ e =>
    cases e with
    | zero => decide
    | succ e =>
      cases e with
      | zero => decide
      | succ e => exact Nat.le_refl 16

private theorem shelterShrink (e : Nat) (he : e < 3) :
    3 * shelterLength (e + 1) = shelterLength e := by
  have choices : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases choices with (rfl | rfl | rfl) <;> decide

private theorem strideCases (s : Nat) (hs : s < 3) :
    2 ^ s = 1 ∨ 2 ^ s = 2 ∨ 2 ^ s = 4 := by
  have choices : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases choices with (rfl | rfl | rfl) <;> decide

private theorem shelterSpan (e s : Nat) (he : e < 3) (hs : s ≤ e) :
    3 * shelterLength (e + 1) * 2 ^ s ≤ 512 := by
  have choices : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases choices with (rfl | rfl | rfl)
  · have h : s = 0 := by omega
    subst s
    decide
  · have h : s = 0 ∨ s = 1 := by omega
    rcases h with (rfl | rfl) <;> decide
  · have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h with (rfl | rfl | rfl) <;> decide

private def affine (reads offset x : Nat) : Nat :=
  (2 ^ reads * x + offset) % 512

private theorem affineBound (s c x : Nat) : affine s c x < 512 :=
  Nat.mod_lt _ (by decide)

private theorem affineShift (s c x k : Nat) :
    (affine s c x + k) % 512 = affine s (c + k) x := by
  unfold affine
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem affineDouble (s c x : Nat) :
    2 * affine s c x % 512 = affine (s + 1) (2 * c) x := by
  unfold affine
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc,
    Nat.mul_comm 2 (2 ^ s)]

private def highHistory (offsets : Nat → Nat) (reads x : Nat) : Prop :=
  ∀ i, i < reads → 8 ≤ affine i (offsets i) x % 16

private structure ShelterData (windows : List Nat) where
  low : Nat
  reads : Nat
  posOffset : Nat
  queryOffset : Nat → Nat
  readsBound : reads ≤ windows.countP expensive
  intervalBound : low + shelterLength (windows.countP expensive) ≤ 512
  runOf :
    ∀ x, low ≤ x → x < low + shelterLength (windows.countP expensive) →
      highHistory queryOffset reads x →
      run step (outerAt x) (windows.flatMap blockWord) = outerAt (affine reads posOffset x)

private theorem runSnoc (s : State) (windows : List Nat) (k : Nat) :
    run step s ((windows ++ [k]).flatMap blockWord) =
      block k (run step s (windows.flatMap blockWord)) := by
  rw [List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, runAppend, runBlock]

private def initialShelter : ShelterData [] where
  low := 0
  reads := 0
  posOffset := 0
  queryOffset := fun _ => 0
  readsBound := by decide
  intervalBound := by decide
  runOf := by
    intro x _ hx _
    change outerAt x = outerAt (affine 0 0 x)
    have h : x < 512 := Nat.lt_trans hx (by decide : 432 < 512)
    simp [affine, Nat.mod_eq_of_lt h]

private def extendMiss {windows : List Nat} (d : ShelterData windows)
    (k low : Nat) (hle : d.low ≤ low)
    (hsub : low + shelterLength ((windows ++ [k]).countP expensive) ≤
      d.low + shelterLength (windows.countP expensive))
    (miss : ∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
      block k (outerAt (affine d.reads d.posOffset x)) =
        outerAt ((affine d.reads d.posOffset x + k) % 512)) :
    ShelterData (windows ++ [k]) where
  low := low
  reads := d.reads
  posOffset := d.posOffset + k
  queryOffset := d.queryOffset
  readsBound := by
    rw [List.countP_append]
    exact Nat.le_trans d.readsBound (Nat.le_add_right _ _)
  intervalBound := Nat.le_trans hsub d.intervalBound
  runOf := by
    intro x hx₀ hx₁ history
    rw [runSnoc, d.runOf x (Nat.le_trans hle hx₀) (Nat.lt_of_lt_of_le hx₁ hsub) history,
      miss x hx₀ hx₁, affineShift]

private def extendHit {windows : List Nat} (d : ShelterData windows)
    (k low : Nat) (hexp : expensive k = true) (hle : d.low ≤ low)
    (hsub : low + shelterLength ((windows ++ [k]).countP expensive) ≤
      d.low + shelterLength (windows.countP expensive))
    (hit : ∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
      8 ≤ affine d.reads (d.posOffset + k) x % 16 →
      block k (outerAt (affine d.reads d.posOffset x)) =
        outerAt (2 * affine d.reads (d.posOffset + k) x % 512)) :
    ShelterData (windows ++ [k]) where
  low := low
  reads := d.reads + 1
  posOffset := 2 * (d.posOffset + k)
  queryOffset := fun i => if i = d.reads then d.posOffset + k else d.queryOffset i
  readsBound := by
    simp only [List.countP_append, List.countP_singleton, hexp, ite_true]
    exact Nat.add_le_add_right d.readsBound 1
  intervalBound := Nat.le_trans hsub d.intervalBound
  runOf := by
    intro x hx₀ hx₁ history
    have hprior : highHistory d.queryOffset d.reads x := by
      intro i hi
      have h := history i (Nat.lt_trans hi (Nat.lt_succ_self _))
      have hne : i ≠ d.reads := Nat.ne_of_lt hi
      simp only [hne, ite_eq_right] at h
      exact h
    have hnew : 8 ≤ affine d.reads (d.posOffset + k) x % 16 := by
      have h := history d.reads (Nat.lt_succ_self _)
      simp only [ite_eq_left (Eq.refl d.reads)] at h
      exact h
    rw [runSnoc, d.runOf x (Nat.le_trans hle hx₀) (Nat.lt_of_lt_of_le hx₁ hsub) hprior,
      hit x hx₀ hx₁ hnew, affineDouble]

private theorem extendBound (xs ys : List Nat) :
    xs.countP expensive ≤ (xs ++ ys).countP expensive := by
  rw [List.countP_append]
  exact Nat.le_add_right _ _

private theorem turnBit (s c x k : Nat) :
    (affine s c x + k) % 16 = affine s (c + k) x % 16 := by
  rw [← Nat.mod_mod_of_dvd (affine s c x + k) (show 16 ∣ 512 by decide), affineShift]

private def extendWindow {windows : List Nat} (d : ShelterData windows)
    (k low : Nat) (hexp : expensive k = true) (hle : d.low ≤ low)
    (hsub : low + shelterLength ((windows ++ [k]).countP expensive) ≤
      d.low + shelterLength (windows.countP expensive))
    (singleRegion :
      (∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
        ¬ InWindow k (affine d.reads d.posOffset x)) ∨
      (∀ x, low ≤ x → x < low + shelterLength ((windows ++ [k]).countP expensive) →
        InWindow k (affine d.reads d.posOffset x))) :
    Nonempty (ShelterData (windows ++ [k])) := by
  cases singleRegion with
  | inl hm =>
    exact ⟨extendMiss d k low hle hsub
      (fun x hlo hhi => gateMiss _ _ (affineBound _ _ _) (hm x hlo hhi))⟩
  | inr hh =>
    refine ⟨extendHit d k low hexp hle hsub ?_⟩
    intro x hlo hhi hbit
    have rawBit : 8 ≤ (affine d.reads d.posOffset x + k) % 16 := by
      rw [turnBit]
      exact hbit
    rw [gateHitHigh _ _ (affineBound _ _ _) (hh x hlo hhi) rawBit,
      ← Nat.mul_mod_mod, affineShift]

private theorem expensiveRange {k : Nat} (h : expensive k = true) :
    8705 ≤ k % 10240 ∧ k % 10240 ≤ 9727 := by
  exact of_decide_eq_true h

private theorem cheapRange {k : Nat} (h : expensive k ≠ true) :
    ¬ (8705 ≤ k % 10240 ∧ k % 10240 ≤ 9727) := by
  intro range
  exact h (decide_eq_true range)

private theorem extendOne {windows : List Nat} (d : ShelterData windows) (k : Nat)
    (small : (windows ++ [k]).countP expensive ≤ 3) :
    Nonempty (ShelterData (windows ++ [k])) := by
  by_cases hexp : expensive k = true
  · let e := windows.countP expensive
    let L := shelterLength (e + 1)
    have count : (windows ++ [k]).countP expensive = e + 1 := by
      simp only [List.countP_append, List.countP_singleton, hexp, ite_true, e]
    have he : e < 3 := by omega
    have span : 3 * L = shelterLength e := shelterShrink e he
    have lp : 0 < L := Nat.lt_of_lt_of_le (by decide) (shelterBounds (e + 1))
    have rs : d.reads < 3 := Nat.lt_of_le_of_lt d.readsBound he
    have hspan : 3 * L * 2 ^ d.reads ≤ 512 := shelterSpan e d.reads he d.readsBound
    let t := k % 10240
    have hr : 8705 ≤ t ∧ t ≤ 9727 := expensiveRange hexp
    by_cases before : t ≤ 9216
    · obtain ⟨low, hlo, hb, side⟩ := BranchInterval.uniformChunk d.low L
        (2 ^ d.reads) d.posOffset (9216 - t) lp (strideCases d.reads rs) hspan
      have hs : low + shelterLength ((windows ++ [k]).countP expensive) ≤
          d.low + shelterLength (windows.countP expensive) := by
        rw [count, ← span]
        exact hb
      refine extendWindow d k low hexp hlo hs ?_
      rcases side with (below | above)
      · left
        intro x hx₀ hx₁
        rw [count] at hx₁
        have b : affine d.reads d.posOffset x < 9216 - t := below x hx₀ hx₁
        change ¬ (9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728)
        omega
      · right
        intro x hx₀ hx₁
        rw [count] at hx₁
        have a : 9216 - t ≤ affine d.reads d.posOffset x := above x hx₀ hx₁
        have bound := affineBound d.reads d.posOffset x
        change 9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728
        omega
    · obtain ⟨low, hlo, hb, side⟩ := BranchInterval.uniformChunk d.low L
        (2 ^ d.reads) d.posOffset (9728 - t) lp (strideCases d.reads rs) hspan
      have hs : low + shelterLength ((windows ++ [k]).countP expensive) ≤
          d.low + shelterLength (windows.countP expensive) := by
        rw [count, ← span]
        exact hb
      refine extendWindow d k low hexp hlo hs ?_
      rcases side with (below | above)
      · right
        intro x hx₀ hx₁
        rw [count] at hx₁
        have b : affine d.reads d.posOffset x < 9728 - t := below x hx₀ hx₁
        change 9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728
        omega
      · left
        intro x hx₀ hx₁
        rw [count] at hx₁
        have a : 9728 - t ≤ affine d.reads d.posOffset x := above x hx₀ hx₁
        change ¬ (9216 ≤ t + affine d.reads d.posOffset x ∧
          t + affine d.reads d.posOffset x < 9728)
        omega
  · have hsub : d.low + shelterLength ((windows ++ [k]).countP expensive) ≤
        d.low + shelterLength (windows.countP expensive) := by
      simp only [List.countP_append, List.countP_singleton, hexp, ite_false, Nat.add_zero]
      exact Nat.le_refl _
    exact ⟨extendMiss d k d.low (Nat.le_refl _) hsub
      (fun x _ _ => gateCheap _ _ (affineBound _ _ _) (cheapRange hexp))⟩

private theorem extendAll (ys : List Nat) (xs : List Nat) (d : ShelterData xs)
    (small : (xs ++ ys).countP expensive ≤ 3) : Nonempty (ShelterData (xs ++ ys)) := by
  induction ys generalizing xs with
  | nil => simpa only [List.append_nil] using Nonempty.intro d
  | cons k ys ih =>
    have eq : xs ++ k :: ys = (xs ++ [k]) ++ ys := by simp only [List.append_assoc, List.singleton_append]
    rw [eq] at small ⊢
    obtain ⟨next⟩ := extendOne d k (Nat.le_trans (extendBound (xs ++ [k]) ys) small)
    exact ih (xs ++ [k]) next small

/-- With at most three preceding expensive windows, some initially present
outer anchor survives them and reaches the target at the final active gate. -/
theorem activeShelter (xs : List Nat) (small : xs.countP expensive ≤ 3)
    (k : Nat) (active : k % 10240 = 9216) :
    ∃ j : Fin 512, run step (outerAt j.val) (xs.flatMap blockWord ++ blockWord k) = .q := by
  have nonempty : Nonempty (ShelterData xs) := by
    simpa only [List.nil_append] using extendAll xs [] initialShelter small
  obtain ⟨d⟩ := nonempty
  have readsSmall : d.reads < 4 := Nat.lt_succ_of_le (Nat.le_trans d.readsBound small)
  let offset : Nat → Nat := fun i =>
    if i = d.reads then d.posOffset + k else d.queryOffset i
  obtain ⟨x, hlo, h16, hprior, hfinal⟩ :=
    BitWitness.earlierHighFinalLowMod512 d.low d.reads readsSmall offset
  have hx : x < d.low + shelterLength (xs.countP expensive) :=
    Nat.lt_of_lt_of_le h16 (Nat.add_le_add_left (shelterBounds _) _)
  have hx512 : x < 512 := Nat.lt_of_lt_of_le hx d.intervalBound
  have hhistory : highHistory d.queryOffset d.reads x := by
    intro i hi
    have h := hprior i hi
    have hne : i ≠ d.reads := Nat.ne_of_lt hi
    simp only [offset, hne, ite_eq_right] at h
    exact h
  have hbit : (affine d.reads d.posOffset x + k) % 16 < 8 := by
    rw [turnBit]
    have h := hfinal
    simp only [offset, ite_eq_left (Eq.refl d.reads)] at h
    exact h
  refine ⟨⟨x, hx512⟩, ?_⟩
  rw [runAppend, d.runOf x hlo hx hhistory, runBlock]
  exact gateActiveLow _ _ (affineBound _ _ _) active hbit

end StateAvoidance.Counterexample

-- source: problems/05-state-avoidance/resolution/lean/Resolution.lean

namespace StateAvoidance.Counterexample

private def present (w : List Letter) (t : State) : Prop :=
  ∃ s : State, run step s w = t

private theorem extendPresent (u v : List Letter) (s : State) (h : present u s) :
    present (u ++ v) (run step s v) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by rw [runAppend, hx]⟩

private theorem guards (initial : Nat) (windows : List Nat)
    (short : windows.countP expensive ≤ 4) :
    present (blockWord initial ++ windows.flatMap blockWord) .q ∧
      present (blockWord initial ++ windows.flatMap blockWord) (guardAt 0) := by
  have inductiveProof (rev : List Nat) (bound : rev.reverse.countP expensive ≤ 4) :
      present (blockWord initial ++ rev.reverse.flatMap blockWord) .q ∧
        present (blockWord initial ++ rev.reverse.flatMap blockWord) (guardAt 0) := by
    induction rev with
    | nil =>
      simp only [List.reverse_nil, List.flatMap_nil, List.append_nil]
      exact ⟨(firstGateImage initial .q).mpr (Or.inl rfl),
        (firstGateImage initial (guardAt 0)).mpr (Or.inr (Or.inl rfl))⟩
    | cons k rev ih =>
      simp only [List.reverse_cons, List.countP_append, List.countP_singleton] at bound
      obtain ⟨oldQ, oldGuard⟩ := ih (by omega)
      let prefixWord := blockWord initial ++ rev.reverse.flatMap blockWord
      have newGuard : present (prefixWord ++ blockWord k) (guardAt 0) := by
        have h := extendPresent prefixWord (blockWord k) .q oldQ
        simpa only [runBlock, block, clockBy, gate] using h
      have newQ : present (prefixWord ++ blockWord k) .q := by
        by_cases active : k % 10240 = 9216
        · have costly : expensive k = true := by simp [expensive, registerSize, active]
          rw [ite_eq_left costly] at bound
          obtain ⟨j, shelter⟩ := activeShelter rev.reverse (by omega) k active
          obtain ⟨s, start⟩ := (firstGateImage initial (outerAt j.val)).mpr
            (Or.inr (Or.inr ⟨j, rfl⟩))
          refine ⟨s, ?_⟩
          simpa only [prefixWord, List.append_assoc, runAppend, start] using
            (show run step s (blockWord initial ++ (rev.reverse.flatMap blockWord ++ blockWord k)) = .q by
              rw [runAppend, start, shelter])
        · have h := extendPresent prefixWord (blockWord k) (guardAt 0) oldGuard
          have transports : block k (guardAt 0) = .q := by
            change (if (0 % 10240 + k) % 10240 = 9216 then outerAt 0 else State.q) = _
            simp [active]
          rw [runBlock, transports] at h
          exact h
      simpa only [prefixWord, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc] using And.intro newQ newGuard
  simpa only [List.reverse_reverse] using
    inductiveProof windows.reverse (by simpa only [List.reverse_reverse] using short)

/-- Every word shorter than the stated lower bound has a starting state ending at q. -/
theorem targetPresent (w : List Letter) (short : w.length < 43531) :
    ∃ s, run step s w = .q := by
  obtain ⟨windows, tail, rfl⟩ := wordSchedule w
  cases windows with
  | nil =>
    exact ⟨.q, by simp only [scheduleWord, List.flatMap_nil, List.nil_append, runClock, clockBy]⟩
  | cons k xs =>
    have small : xs.countP expensive ≤ 4 := by
      apply atMostFourOfShorter k xs tail
      simpa only [scheduleWord, List.flatMap_cons, List.append_assoc] using short
    obtain ⟨s, hs⟩ := (guards k xs small).1
    refine ⟨s, ?_⟩
    have keeps := (trailingClockPreservesQ (run step s (blockWord k ++ xs.flatMap blockWord)) tail).mpr hs
    simpa only [scheduleWord, List.flatMap_cons, runAppend] using keeps

theorem avoidanceLowerBound (w : List Letter) (h : Avoids step .q w) : 43531 ≤ w.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨s, hs⟩ := targetPresent w short
  exact h s hs

theorem conjectureFalse : ¬ StateAvoidance.Conjecture := by
  apply refutesConjecture
  intro w short h
  have lower := avoidanceLowerBound w h
  omega

end StateAvoidance.Counterexample
