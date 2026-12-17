import Capacity

/-!
Comparison of finite assignments with delayed reservations.

A row's ordered supply marks have addresses (including their policies) and
Boolean roles. A missing mark has no address. The time at which a supply
role is settled may depend on the copy and mark number, but successive
marks of one copy must be settled at strictly increasing times.

The theorem is parametric. The order of matching and the interpretation
of its input and output records are external data. In particular this
module does not count schedules or read the tables of a numerical plan.
-/

namespace C7.Delay
set_option maxHeartbeats 3500000
variable {A N C R L I O : Type}

/-- A conditional separation in a request that has a common address. -/
def Opposite (u v : L → Option Bool) : Prop :=
  ∃ a p q, u a = some p ∧ v a = some q ∧ p ≠ q

/-- A supply comparison must agree through the first differing address,
and have distinct roles there. A proper prefix does not qualify. -/
def Split (u v : Nat → Option (L × Bool)) : Prop :=
  ∃ k a p q, (∀ j, j < k → u j = v j) ∧ u k = some (a,p) ∧
    v k = some (a,q) ∧ p ≠ q

def addr (u : Option (L × Bool)) : Option L := Option.map Prod.fst u

theorem split_addr {u v : Nat → Option (L × Bool)} {i : Nat}
    (h : Split u v) (prev : ∀ j, j < i → u j = v j) :
    addr (u i) = addr (v i) := by
  obtain ⟨k,a,p,q,earlier,hu,hv,diff⟩ := h
  rcases Nat.lt_trichotomy i k with lt|eq|gt
  · rw [earlier i lt]
  · rw [eq,hu,hv]
    rfl
  · have vq := prev k gt
    rw [hu,hv] at vq
    exact False.elim (diff (congrArg Prod.snd (Option.some.inj vq)))

/-- Children are indexed by matching step and position within the step.
Missing children permit steps of different sizes and empty steps.
An output records the choices of a whole subtree, including its writes
and releases at the parent. The input includes the reserved locations. -/
structure Tree (A N C R L I O : Type) where
  root : N
  rank : N → Nat
  child : N → Nat → Nat → Option N
  below : ∀ n s j m, child n s j = some m → rank m < rank n
  step : N → C → Nat → Nat
  later : ∀ n c i j, i < j → step n c i < step n c j
  row : A → N → C → R
  req : R → L → Option Bool
  offer : R → Nat → Option (L × Bool)
  input : A → N → I
  output : A → N → O

namespace Tree
variable (T : Tree A N C R L I O)

/-- Agreement of all tags settled strictly before s. -/
def Past (x y : A) (n : N) (s : Nat) : Prop :=
  ∀ c k, T.step n c k < s → T.offer (T.row x n c) k = T.offer (T.row y n c) k

/-- Equality of all addresses needed for step s, including absences. -/
def Visible (x y : A) (n : N) (s : Nat) : Prop :=
  ∀ c k, T.step n c k ≤ s →
    addr (T.offer (T.row x n c) k) = addr (T.offer (T.row y n c) k)

def Reply (x y : A) (n : N) (s j : Nat) : Prop :=
  ∀ m, T.child n s j = some m → T.output x m = T.output y m

def Done (x y : A) (n : N) (s : Nat) : Prop :=
  ∀ t, t < s → ∀ j, T.Reply x y n t j

/-- The two deterministic properties of a schedule. Routing a child may
inspect preceding releases, but cannot use any future replies. Readout can
use all replies to the step, including the last child. Neither condition
uses nonseparation of the final words. -/
structure Schedule : Prop where
  route : ∀ x y n s j m, T.input x n = T.input y n →
    T.Past x y n s → T.Visible x y n s → T.Done x y n s →
    (∀ i, i < j → T.Reply x y n s i) → T.child n s j = some m →
    T.input x m = T.input y m
  readout : ∀ x y n s, T.input x n = T.input y n →
    T.Past x y n s → T.Visible x y n s → T.Done x y n (s+1) →
    ∀ c k, T.step n c k = s →
      T.offer (T.row x n c) k = T.offer (T.row y n c) k

/-- Local obligations about words. Comparison and the joint-code rule
are separate so that opposite roles do not by themselves assert a gap.
The final rule covers the words within the chosen rows and the joint
words for identical requests at identical addresses. -/
structure Local (apart : A → A → Prop) : Prop where
  compare : ∀ x y n c, T.row x n c ≠ T.row y n c →
    apart x y ∨ Opposite (T.req (T.row x n c)) (T.req (T.row y n c)) ∨
      Split (T.offer (T.row x n c)) (T.offer (T.row y n c))
  joint : ∀ x y n c, T.input x n = T.input y n →
    Opposite (T.req (T.row x n c)) (T.req (T.row y n c)) → apart x y
  finish : ∀ x y n, T.input x n = T.input y n →
    (∀ c, T.row x n c = T.row y n c) →
    (∀ s j, T.Reply x y n s j) → T.output x n = T.output y n ∨ apart x y

variable {T} {apart : A → A → Prop} {x y : A} {n : N}

theorem local_split (h : T.Local apart) (bad : ¬ apart x y)
    (same : T.input x n = T.input y n) (c : C)
    (d : T.row x n c ≠ T.row y n c) :
    Split (T.offer (T.row x n c)) (T.offer (T.row y n c)) := by
  rcases h.compare x y n c d with e|e|e
  · exact False.elim (bad e)
  · exact False.elim (bad (h.joint x y n c same e))
  · exact e

theorem visible_of_past (h : T.Local apart) (bad : ¬ apart x y)
    (same : T.input x n = T.input y n) {s : Nat} (past : T.Past x y n s) :
    T.Visible x y n s := by
  intro c k ontime
  by_cases d : T.row x n c = T.row y n c
  · rw [d]
  apply split_addr (local_split h bad same c d)
  intro j before
  exact past c j (Nat.lt_of_lt_of_le (T.later n c j k before) ontime)

theorem replay (schedule : T.Schedule) (h : T.Local apart) (bad : ¬ apart x y)
    (same : T.input x n = T.input y n)
    (children : ∀ m, T.rank m < T.rank n → T.input x m = T.input y m →
      T.output x m = T.output y m) (s : Nat) :
    T.Past x y n s ∧ T.Done x y n s := by
  induction s with
  | zero =>
    exact ⟨fun _ _ ht => False.elim (Nat.not_lt_zero _ ht),
           fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
  | succ s ih =>
    obtain ⟨past,done⟩ := ih
    have visible := visible_of_past h bad same past
    have next : ∀ j, T.Reply x y n s j := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j prev =>
        intro m he
        have equal := schedule.route x y n s j m same past visible done prev he
        exact children m (T.below n s j m he) equal
    have allDone : T.Done x y n (s+1) := by
      intro t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with earlier|e
      · exact done t earlier
      · rw [e]
        exact next
    refine ⟨?_,allDone⟩
    intro c k before
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with earlier|e
    · exact past c k earlier
    · exact schedule.readout x y n s same past visible allDone c k e

theorem decode (schedule : T.Schedule) (h : T.Local apart)
    (bad : ¬ apart x y) (n : N) (same : T.input x n = T.input y n) :
    T.output x n = T.output y n := by
  generalize e : T.rank n = b
  induction b using Nat.strongRecOn generalizing n with
  | ind b ih =>
    have children : ∀ m, T.rank m < T.rank n → T.input x m = T.input y m →
        T.output x m = T.output y m := by
      intro m below equal
      exact ih (T.rank m) (by omega) m equal rfl
    have allSteps := replay schedule h bad same children
    have rows : ∀ c, T.row x n c = T.row y n c := by
      intro c
      apply Classical.byContradiction
      intro neq
      obtain ⟨k,a,p,q,_,hp,hq,diff⟩ := local_split h bad same c neq
      have id := (allSteps (T.step n c k+1)).1 c k (Nat.lt_succ_self _)
      rw [hp,hq] at id
      exact diff (congrArg Prod.snd (Option.some.inj id))
    have allReplies : ∀ s j, T.Reply x y n s j :=
      fun s => (allSteps (s+1)).2 s (Nat.lt_succ_self _)
    exact (h.finish x y n same rows allReplies).resolve_right bad

theorem separated (schedule : T.Schedule) (h : T.Local apart)
    (fixed : ∀ x y, T.input x T.root = T.input y T.root)
    (complete : ∀ x y, T.output x T.root = T.output y T.root → x = y)
    (x y : A) (diff : x ≠ y) : apart x y := by
  apply Classical.byContradiction
  intro bad
  exact diff (complete x y (decode schedule h bad T.root (fixed x y)))

/-- A common coordinate with separated letters, even for partial words. -/
def gap {d : Nat} (v w : Fin d → Option (Fin 7)) : Prop :=
  ∃ k a b, v k = some a ∧ w k = some b ∧ 1 < Seven.dist a b

theorem toCode {m d : Nat} {T : Tree (Fin m) N C R L I O}
    (word : Fin m → Fin d → Option (Fin 7))
    (schedule : T.Schedule) (h : T.Local (fun x y => gap (word x) (word y)))
    (fixed : ∀ x y, T.input x T.root = T.input y T.root)
    (complete : ∀ x y, T.output x T.root = T.output y T.root → x = y) :
    C7.Code m d := by
  apply C7.fromDistance
  refine ⟨fun x k => (word x k).getD 0, ?_⟩
  intro x y diff
  obtain ⟨k,a,b,ha,hb,g⟩ := separated schedule h fixed complete x y diff
  refine ⟨k,?_⟩
  simpa [ha,hb] using g

#print axioms C7.Delay.Tree.separated
#print axioms C7.Delay.Tree.toCode
end Tree
end C7.Delay
