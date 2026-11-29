import Std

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
