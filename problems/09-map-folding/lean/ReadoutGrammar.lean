import Std

/-!
Combinatorial lemmas for a binary grammar deriving three-pass readouts.
The grammar size lower bound uses these lemmas with its separate
symbol and splice argument.
-/

namespace MapFolding.ReadoutGrammar

inductive Tree (α : Type) where
  | empty : Tree α
  | leaf : α → Tree α
  | cat : Tree α → Tree α → Tree α

def Tree.yield : Tree α → List α
  | .empty => []
  | .leaf a => [a]
  | .cat left right => left.yield ++ right.yield

inductive Subtree : Tree α → Tree α → Prop where
  | self (tree : Tree α) : Subtree tree tree
  | left {small big other} : Subtree small big → Subtree small (.cat big other)
  | right {small big other} : Subtree small big → Subtree small (.cat other big)

/-- A subtree always supplies a contiguous factor of the full yield. -/
theorem subtree_yield_factor {node tree : Tree α} (part : Subtree node tree) :
    ∃ pre post, tree.yield = pre ++ node.yield ++ post := by
  induction part with
  | self => exact ⟨[],[],by simp⟩
  | @left big other part ih =>
    obtain ⟨pre, post, eq⟩ := ih
    exact ⟨pre, post ++ other.yield, by simp [Tree.yield, eq, List.append_assoc]⟩
  | @right big other part ih =>
    obtain ⟨pre, post, eq⟩ := ih
    exact ⟨other.yield ++ pre, post, by simp [Tree.yield, eq, List.append_assoc]⟩

/-- A binary concatenation tree with yield longer than k has a subtree
with yield length in (k, 2k], provided k is positive. Empty leaves are allowed. -/
theorem heavy_subtree (tree : Tree α) {k : Nat} (positive : 0 < k)
    (heavy : k < tree.yield.length) :
    ∃ node : Tree α, Subtree node tree ∧ k < node.yield.length ∧ node.yield.length ≤ 2*k := by
  induction tree with
  | empty => simp [Tree.yield] at heavy
  | leaf a => simp [Tree.yield] at heavy; omega
  | cat x y ihx ihy =>
    by_cases bounded : (Tree.cat x y).yield.length ≤ 2*k
    · exact ⟨.cat x y, .self _, heavy, bounded⟩
    · by_cases hx : k < x.yield.length
      · obtain ⟨node, part, lo, hi⟩ := ihx hx
        exact ⟨node, .left part, lo, hi⟩
      · have hy : k < y.yield.length := by
          simp only [Tree.yield, List.length_append] at bounded
          omega
        obtain ⟨node, part, lo, hi⟩ := ihy hy
        exact ⟨node, .right part, lo, hi⟩

theorem heavy_subtree_of_three_passes (tree : Tree α) {k : Nat} (positive : 0 < k)
    (length : tree.yield.length = 3*k) :
    ∃ node : Tree α, Subtree node tree ∧ k < node.yield.length ∧ node.yield.length ≤ 2*k :=
  heavy_subtree tree positive (by omega)

def InInterval (start len position : Nat) : Prop :=
  start ≤ position ∧ position < start + len

/-- In a half-open interval of length at most 2k, two positions separated
by exactly 2k cannot both occur. -/
theorem one_copy_survives {k len : Nat} (small : len ≤ 2*k) (start j : Nat) :
    ¬ InInterval start len j ∨ ¬ InInterval start len (j+2*k) := by
  unfold InInterval
  omega

def threePass (word : List α) : List α := word ++ word.reverse ++ word

/-- The left and right readout copies record the same coordinate.
Use optional indexing to state this independently of a proof argument. -/
theorem two_outer_copies (word : List α) {j : Nat} (within : j < word.length) :
    (threePass word)[j]? = word[j]? ∧
    (threePass word)[j+2*word.length]? = word[j]? := by
  have shifted : 2*word.length ≤ j+2*word.length := by omega
  have twice : (word ++ word.reverse).length = 2*word.length := by
    simp
    omega
  constructor
  · unfold threePass
    rw [List.getElem?_append_left (by omega : j < (word ++ word.reverse).length),
      List.getElem?_append_left within]
  · unfold threePass
    rw [List.getElem?_append_right (by omega : (word ++ word.reverse).length ≤ j+2*word.length)]
    have index : j+2*word.length - (word ++ word.reverse).length = j := by omega
    rw [index]

/-- Equal-length three-pass readouts that agree outside the same interval
of length at most 2k encode the same underlying word. -/
theorem exterior_determines_word (x y : List α) {k start len : Nat}
    (hx : x.length = k) (hy : y.length = k) (small : len ≤ 2*k)
    (same : ∀ i, i < 3*k → ¬ InInterval start len i →
      (threePass x)[i]? = (threePass y)[i]?) : x = y := by
  apply List.ext_getElem?
  intro j
  by_cases within : j < k
  · have xCopies := two_outer_copies x (j := j) (by omega)
    have yCopies := two_outer_copies y (j := j) (by omega)
    rcases one_copy_survives small start j with first | last
    · exact xCopies.1.symm.trans ((same j (by omega) first).trans yCopies.1)
    · rw [hx] at xCopies
      rw [hy] at yCopies
      exact xCopies.2.symm.trans ((same (j+2*k) (by omega) last).trans yCopies.2)
  · rw [List.getElem?_eq_none (by omega : x.length ≤ j),
      List.getElem?_eq_none (by omega : y.length ≤ j)]

/-- Replacing a contiguous derived factor of length at most 2k by an
equal-length factor can yield another three-pass readout only for the
same underlying word. -/
theorem equal_length_substitution_unique (x y pre first second post : List α)
    {k : Nat} (hx : x.length = k) (hy : y.length = k)
    (xYield : threePass x = pre ++ first ++ post)
    (yYield : threePass y = pre ++ second ++ post)
    (equal : first.length = second.length) (small : first.length ≤ 2*k) : x = y := by
  apply exterior_determines_word x y hx hy small (start := pre.length)
  intro i _ outside
  rw [xYield, yYield]
  by_cases early : i < pre.length
  · rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_left early, List.getElem?_append_left early]
  · have past : pre.length+first.length ≤ i := by
      unfold InInterval at outside
      omega
    have firstPast : (pre ++ first).length ≤ i := by simpa using past
    have secondPast : (pre ++ second).length ≤ i := by simpa [← equal] using past
    rw [List.getElem?_append_right firstPast, List.getElem?_append_right secondPast]
    simp [equal]

end MapFolding.ReadoutGrammar
