import Std

/-!
Deterministic fooling-set bounds for any encoding of equality as concatenated
prefixes and suffixes, including encodings with fixed padding. Applying these
results to map folding requires a separate reduction.
-/

namespace MapFolding.StreamEquality

private theorem length_le_of_nodup_subset [BEq α] [LawfulBEq α]
    {xs ys : List α} (distinct : xs.Nodup) (includes : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a tail ih =>
    have parts := List.nodup_cons.mp distinct
    have present : a ∈ ys := includes (by simp)
    have remaining : tail ⊆ ys.erase a := by
      intro x hx
      have ne : x ≠ a := fun eq => parts.1 (eq ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (includes (by simp [hx]))
    have bound := ih parts.2 remaining
    rw [List.length_erase_of_mem present] at bound
    have pos := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

private theorem fin_cardinality {f : Fin n → Fin k}
    (injective : ∀ ⦃a b⦄, f a = f b → a = b) : n ≤ k := by
  let outputs := List.ofFn f
  have distinct : outputs.Nodup := by
    change outputs.Pairwise (· ≠ ·)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj less same
    simp only [outputs, List.getElem_ofFn] at same
    have equal := congrArg Fin.val (injective same)
    exact (Nat.ne_of_lt less) equal
  have includes : outputs ⊆ List.finRange k := by
    intro x _
    exact List.mem_ofFn.mpr ⟨x, rfl⟩
  simpa [outputs] using length_le_of_nodup_subset distinct includes

variable {Symbol State Index : Type}

/-- Accepting diagonal inputs with distinguishable mixed inputs require distinct
configurations after their prefixes. Any fixed padding belongs to either block. -/
theorem prefix_config_injective (step : State → Symbol → State)
    (initial : State) (accepts : State → Bool) (leftBlock rightBlock : Index → List Symbol)
    (correct : ∀ x y, accepts ((leftBlock x ++ rightBlock y).foldl step initial) = true ↔ x = y) :
    ∀ ⦃x y⦄, (leftBlock x).foldl step initial = (leftBlock y).foldl step initial → x = y := by
  intro x y shared
  apply (correct x y).mp
  rw [List.foldl_append, shared, ← List.foldl_append]
  exact (correct y y).mpr rfl

/-- Equality on `2^m` indexed words needs at least `2^m` cut configurations. -/
theorem one_pass_configurations (step : Fin k → Symbol → Fin k)
    (initial : Fin k) (accepts : Fin k → Bool)
    (leftBlock rightBlock : Fin (2^m) → List Symbol)
    (correct : ∀ x y, accepts ((leftBlock x ++ rightBlock y).foldl step initial) = true ↔ x = y) :
    2^m ≤ k :=
  fin_cardinality (prefix_config_injective step initial accepts leftBlock rightBlock correct)

/-- A deterministic two-party protocol that sends exactly `messages` messages.
At a leaf the right party produces the output. A node's descendants
encode the common history, so the speaker may depend on that history. -/
inductive Protocol (Left Right : Type) (k : Nat) : Nat → Type where
  | finish (output : Right → Bool) : Protocol Left Right k 0
  | sendLeft (send : Left → Fin k) (next : Fin k → Protocol Left Right k messages) :
      Protocol Left Right k (messages + 1)
  | sendRight (send : Right → Fin k) (next : Fin k → Protocol Left Right k messages) :
      Protocol Left Right k (messages + 1)

def Protocol.accepts (p : Protocol Left Right k messages) (x : Left) (y : Right) : Bool :=
  match p with
  | .finish output => output y
  | .sendLeft send next => (next (send x)).accepts x y
  | .sendRight send next => (next (send y)).accepts x y

private def prepend (head : Fin k) (tail : Fin (k^messages)) :
    Fin (k^(messages+1)) :=
  ⟨k * tail.val + head.val, by
    rw [Nat.pow_succ, Nat.mul_comm (k^messages)]
    calc
      k * tail.val + head.val < k * tail.val + k := Nat.add_lt_add_left head.isLt _
      _ = k * (tail.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ k * k^messages := Nat.mul_le_mul_left _ tail.isLt⟩

private theorem prepend_injective {b b' : Fin k} {t t' : Fin (k^messages)}
    (h : prepend b t = prepend b' t') : b = b' ∧ t = t' := by
  have vals : k * t.val + b.val = k * t'.val + b'.val := congrArg Fin.val h
  constructor
  · apply Fin.ext
    have mods := congrArg (· % k) vals
    simpa [Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt b'.isLt] using mods
  · apply Fin.ext
    have divs := congrArg (· / k) vals
    simpa [Nat.mul_add_div b.pos, Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt b'.isLt]
      using divs

def Protocol.transcript (p : Protocol Left Right k messages) (x : Left) (y : Right) : Fin (k^messages) :=
  match p with
  | .finish _ => ⟨0, by simp⟩
  | .sendLeft send next => prepend (send x) ((next (send x)).transcript x y)
  | .sendRight send next => prepend (send y) ((next (send y)).transcript x y)

/-- Equal transcripts allow replacing the left input while preserving the
right party's output. This is the cut-splicing property for many messages. -/
theorem Protocol.splice (p : Protocol Left Right k messages) {a b : Left} {c d : Right}
    (same : p.transcript a c = p.transcript b d) :
    p.accepts a d = p.accepts b d := by
  induction p with
  | finish => rfl
  | sendLeft send next ih =>
    obtain ⟨message, _⟩ := prepend_injective same
    simp only [Protocol.accepts, message]
    apply ih (send b)
    simpa only [Protocol.transcript, message] using (prepend_injective same).2
  | sendRight send next ih =>
    obtain ⟨message, _⟩ := prepend_injective same
    simp only [Protocol.accepts]
    apply ih (send d)
    simpa only [Protocol.transcript, message] using (prepend_injective same).2

/-- The `2^m` accepting diagonal inputs have distinct complete transcripts. -/
theorem communications_capacity
    (p : Protocol Left Right k messages) (left : Fin (2^m) → Left) (right : Fin (2^m) → Right)
    (correct : ∀ x y, p.accepts (left x) (right y) = true ↔ x = y) : 2^m ≤ k^messages :=
  fin_cardinality (f := fun x => p.transcript (left x) (right x)) (by
    intro x y shared
    exact (correct x y).mp ((p.splice shared).trans ((correct y y).mpr rfl)))

/-- Simulate `p + 1` sequential left-to-right passes across two blocks.
The left party sends its cut configuration each pass. The right party sends
the ending configuration back for every pass except the last. -/
def scanProtocol (step : Nat → Fin k → Symbol → Fin k) (accepts : Fin k → Bool)
    (initial : Fin k) (p : Nat) :
    Protocol (List Symbol) (List Symbol) k (2*p+1) :=
  .sendLeft (fun block => block.foldl (step p) initial) fun middle =>
    match p with
    | 0 => .finish (fun block => accepts (block.foldl (step 0) middle))
    | p+1 => .sendRight (fun block => block.foldl (step (p+1)) middle) fun final =>
      scanProtocol step accepts final p

/-- Run the specified number of full left-to-right scans, retaining all state. -/
def scan (step : Nat → State → Symbol → State) (input : List Symbol) (state : State) :
    Nat → State
  | 0 => state
  | p+1 => scan step input (input.foldl (step p) state) p

theorem scanProtocol_accepts (step : Nat → Fin k → Symbol → Fin k) (accepts : Fin k → Bool)
    (initial : Fin k) (p : Nat) (leftBlock rightBlock : List Symbol) :
    (scanProtocol step accepts initial p).accepts leftBlock rightBlock =
      accepts (scan step (leftBlock ++ rightBlock) initial (p+1)) := by
  induction p generalizing initial with
  | zero =>
    change accepts (rightBlock.foldl (step 0) (leftBlock.foldl (step 0) initial)) =
      accepts ((leftBlock ++ rightBlock).foldl (step 0) initial)
    rw [List.foldl_append]
  | succ p ih =>
    change (scanProtocol step accepts
      (rightBlock.foldl (step (p+1)) (leftBlock.foldl (step (p+1)) initial)) p).accepts
      leftBlock rightBlock =
      accepts (scan step (leftBlock ++ rightBlock)
        ((leftBlock ++ rightBlock).foldl (step (p+1)) initial) (p+1))
    rw [List.foldl_append]
    exact ih _

/-- A deterministic streaming machine with `s` bits of persistent state
needs `(2*p+1)*s ≥ m` when performing `p+1` passes with a public fixed pass index. -/
theorem multi_pass_memory (step : Nat → Fin (2^s) → Symbol → Fin (2^s))
    (initial : Fin (2^s)) (accepts : Fin (2^s) → Bool)
    (leftBlock rightBlock : Fin (2^m) → List Symbol)
    (correct : ∀ x y,
      accepts (scan step (leftBlock x ++ rightBlock y) initial (p+1)) = true ↔ x = y) :
    m ≤ (2*p+1)*s := by
  have bound := communications_capacity (scanProtocol step accepts initial p)
    leftBlock rightBlock (by intro x y; simpa [scanProtocol_accepts] using correct x y)
  rw [← Nat.pow_mul, Nat.mul_comm s] at bound
  exact (Nat.pow_le_pow_iff_right (by decide)).mp bound

end MapFolding.StreamEquality
