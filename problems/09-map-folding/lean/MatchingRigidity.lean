import Std

/-!
Rigidity of an adjacent swap on one directed noncrossing matching page.
The current layer order is encoded by natural-number ranks.
-/

namespace MapFolding.MatchingRigidity

def Between (a b x : Nat) : Prop :=
  (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def Crosses (a b c d : Nat) : Prop :=
  (Between a b c ∧ ¬ Between a b d) ∨ (Between a b d ∧ ¬ Between a b c)

theorem crosses_iff_directed {a b c d : Nat} (ab : a < b) (cd : c < d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Crosses a b c d ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  unfold Crosses Between
  omega

private theorem crosses_flip_first (a b c d : Nat) :
    Crosses b a c d ↔ Crosses a b c d := by
  unfold Crosses Between
  omega

private theorem crosses_flip_second (a b c d : Nat) :
    Crosses a b d c ↔ Crosses a b c d := by
  simp only [Crosses, or_comm]

def exchange (t x : Nat) : Nat :=
  if x = t then t+1 else if x = t+1 then t else x

@[simp] theorem exchange_first (t : Nat) : exchange t t = t+1 := by
  simp [exchange]

@[simp] theorem exchange_second (t : Nat) : exchange t (t+1) = t := by
  simp [exchange]

theorem exchange_other {t x : Nat} (before : x ≠ t) (after : x ≠ t+1) :
    exchange t x = x := by
  simp [exchange, before, after]

/-- Two hinges with different mates toggle their alternation when the
adjacent endpoints t and t+1 exchange positions. -/
theorem adjacent_crossing_toggles {t b d : Nat}
    (b₀ : b ≠ t) (b₁ : b ≠ t+1) (d₀ : d ≠ t) (d₁ : d ≠ t+1) :
    Crosses t b (t+1) d ↔
      ¬ Crosses (exchange t t) (exchange t b) (exchange t (t+1)) (exchange t d) := by
  simp only [exchange_first, exchange_second, exchange_other b₀ b₁, exchange_other d₀ d₁]
  unfold Crosses Between
  omega

abbrev Edge := Nat × Nat

def Touches (e : Edge) (rank : Nat) : Prop := rank = e.1 ∨ rank = e.2

def DisjointMatching (page : Edge → Prop) : Prop :=
  ∀ e f, page e → page f → e ≠ f → ∀ rank, Touches e rank → ¬ Touches f rank

def Valid (page : Edge → Prop) (place : Nat → Nat) : Prop :=
  (∀ e, page e → place e.1 < place e.2) ∧
  (∀ e f, page e → page f → e ≠ f → ¬ Crosses (place e.1) (place e.2) (place f.1) (place f.2))

private theorem crosses_oriented (place : Nat → Nat) (e f : Edge) {t b u d : Nat}
    (repE : e = (t,b) ∨ e = (b,t)) (repF : f = (u,d) ∨ f = (d,u)) :
    Crosses (place e.1) (place e.2) (place f.1) (place f.2) ↔
    Crosses (place t) (place b) (place u) (place d) := by
  rcases repE with rfl | rfl <;> rcases repF with rfl | rfl <;>
    simp only [crosses_flip_first, crosses_flip_second]

/-- A directed noncrossing matching page forbids exchanging adjacent ranks
whenever the page covers both ranks. Hence a perfect page forbids every
adjacent exchange. -/
theorem adjacent_swap_invalid (page : Edge → Prop) (matching : DisjointMatching page)
    (valid : Valid page id) (t : Nat)
    (coversFirst : ∃ e, page e ∧ Touches e t)
    (coversSecond : ∃ f, page f ∧ Touches f (t+1)) :
    ¬ Valid page (exchange t) := by
  intro swapped
  obtain ⟨e, ep, touchesE⟩ := coversFirst
  obtain ⟨f, fp, touchesF⟩ := coversSecond
  by_cases same : e = f
  · subst f
    have forward := valid.1 e ep
    have after := swapped.1 e ep
    unfold Touches at touchesE touchesF
    change e.1 < e.2 at forward
    change exchange t e.1 < exchange t e.2 at after
    rcases touchesE with lo | hi <;> rcases touchesF with lo' | hi'
    · omega
    · rw [← lo, ← hi', exchange_first, exchange_second] at after
      omega
    · omega
    · omega
  · have eAvoids := matching f e fp ep (Ne.symm same) (t+1) touchesF
    have fAvoids := matching e f ep fp same t touchesE
    have eStrict := valid.1 e ep
    have fStrict := valid.1 f fp
    change e.1 < e.2 at eStrict
    change f.1 < f.2 at fStrict
    obtain ⟨b, reprE, b₀, b₁⟩ :
        ∃ b, (e = (t,b) ∨ e = (b,t)) ∧ b ≠ t ∧ b ≠ t+1 := by
      rcases e with ⟨lo,hi⟩
      simp only [Touches] at touchesE eAvoids
      rcases touchesE with rfl | rfl
      · exact ⟨hi, Or.inl rfl, by omega, fun eq => eAvoids (Or.inr eq.symm)⟩
      · exact ⟨lo, Or.inr rfl, by omega, fun eq => eAvoids (Or.inl eq.symm)⟩
    obtain ⟨d, reprF, d₀, d₁⟩ :
        ∃ d, (f = (t+1,d) ∨ f = (d,t+1)) ∧ d ≠ t ∧ d ≠ t+1 := by
      rcases f with ⟨lo,hi⟩
      simp only [Touches] at touchesF fAvoids
      rcases touchesF with eq | eq
      · exact ⟨hi, Or.inl (by rw [eq]), fun h => fAvoids (Or.inr h.symm), by omega⟩
      · exact ⟨lo, Or.inr (by rw [eq]), fun h => fAvoids (Or.inl h.symm), by omega⟩
    have orig : ¬ Crosses t b (t+1) d :=
      (mt (crosses_oriented id e f reprE reprF).mpr) (valid.2 e f ep fp same)
    have new := (mt (crosses_oriented (exchange t) e f reprE reprF).mpr)
      (swapped.2 e f ep fp same)
    exact orig ((adjacent_crossing_toggles b₀ b₁ d₀ d₁).mpr new)

/-! The extension argument applies to any relation of required precedences. -/

def Respects (precedes : α → α → Prop) (order : List α) : Prop :=
  order.Pairwise (fun a b => ¬ precedes b a)

def AdjacentSwap (first second : List α) : Prop :=
  ∃ pre a b post, a ≠ b ∧ first = pre ++ a :: b :: post ∧ second = pre ++ b :: a :: post

private theorem exists_snoc {xs : List α} (nonempty : xs ≠ []) :
    ∃ pre a, xs = pre ++ [a] := by
  induction xs with
  | nil => contradiction
  | cons a tail ih =>
    cases tail with
    | nil => exact ⟨[], a, rfl⟩
    | cons b rest =>
      obtain ⟨pre, last, eq⟩ := ih (by simp)
      exact ⟨a :: pre, last, congrArg (a :: ·) eq⟩

private theorem swap_respects (precedes : α → α → Prop) (pre post : List α) {a b : α}
    (before : Respects precedes (pre ++ a :: b :: post)) (permitted : ¬ precedes a b) :
    Respects precedes (pre ++ b :: a :: post) := by
  obtain ⟨prefixValid, restValid, across⟩ := List.pairwise_append.mp before
  have tail := List.pairwise_cons.mp restValid
  have tail' := List.pairwise_cons.mp tail.2
  have permutation : List.Perm (a :: b :: post) (b :: a :: post) := List.Perm.swap b a post
  apply List.pairwise_append.mpr
  refine ⟨prefixValid, List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with eq | further
    · subst x
      exact permitted
    · exact tail'.1 x further
  · apply List.pairwise_cons.mpr
    exact ⟨fun x hx => tail.1 x (List.mem_cons_of_mem _ hx), tail'.2⟩
  · intro x hx y hy
    exact across x hx y (permutation.mem_iff.mpr hy)

/-- If a finite set of elements has two distinct orders respecting a
precedence relation, one distinct adjacent swap of the first order also
respects it. This is the first-disagreement step for linear extensions. -/
theorem distinct_extensions_admit_swap (precedes : α → α → Prop) {xs ys : List α}
    (permutation : List.Perm xs ys) (left : Respects precedes xs) (right : Respects precedes ys)
    (different : xs ≠ ys) :
    ∃ other, AdjacentSwap xs other ∧ List.Perm xs other ∧ Respects precedes other := by
  induction xs generalizing ys with
  | nil => exact False.elim (different permutation.nil_eq)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (different permutation.eq_nil)
    | cons y ys =>
      by_cases heads : x = y
      · subst y
        have leftParts := List.pairwise_cons.mp left
        have rightParts := List.pairwise_cons.mp right
        have unequalTails : xs ≠ ys := fun eq => different (congrArg (x :: ·) eq)
        obtain ⟨other, ⟨pre,a,b,post,unequal,original,swapped⟩, orderPerm, valid⟩ :=
          ih permutation.cons_inv leftParts.2 rightParts.2 unequalTails
        refine ⟨x :: other, ⟨x :: pre,a,b,post,unequal,?_,?_⟩, orderPerm.cons _, ?_⟩
        · exact congrArg (x :: ·) original
        · exact congrArg (x :: ·) swapped
        · exact List.pairwise_cons.mpr
            ⟨fun a occurs => leftParts.1 a (orderPerm.mem_iff.mpr occurs), valid⟩
      · have inLeft : y ∈ x :: xs := permutation.mem_iff.mpr (by simp)
        obtain ⟨prior, post, splits, notPrior⟩ := List.eq_append_cons_of_mem inLeft
        have nonempty : prior ≠ [] := by
          intro empty
          rw [empty, List.nil_append] at splits
          exact heads (List.cons.inj splits).1
        obtain ⟨pre, a, ends⟩ := exists_snoc nonempty
        have inequality : a ≠ y := by
          intro eq
          subst a
          exact notPrior (by rw [ends]; simp)
        have headSplit : x :: xs = pre ++ a :: y :: post := by
          simpa only [ends, List.append_assoc, List.singleton_append] using splits
        have aInLeft : a ∈ x :: xs := by rw [headSplit]; simp
        have aInRight : a ∈ ys :=
          (List.mem_cons.mp (permutation.mem_iff.mp aInLeft)).resolve_left inequality
        have permitted : ¬ precedes a y := List.rel_of_pairwise_cons right aInRight
        refine ⟨pre ++ y :: a :: post, ⟨pre,a,y,post,inequality,headSplit,rfl⟩, ?_, ?_⟩
        · rw [headSplit]
          exact (List.Perm.swap y a post).append_left pre
        · exact swap_respects precedes pre post (headSplit ▸ left) permitted

/-- A set of valid orders with no valid adjacent swap contains at most
one linear extension of any fixed precedence relation whose extensions
all belong to it. -/
theorem at_most_one_extension (precedes : α → α → Prop) (valid : List α → Prop)
    (noSwap : ∀ xs ys, valid xs → AdjacentSwap xs ys → ¬ valid ys)
    (base : List α)
    (allExtensions : ∀ xs, List.Perm base xs → Respects precedes xs → valid xs)
    {xs ys : List α} (px : List.Perm base xs) (py : List.Perm base ys)
    (xExt : Respects precedes xs) (yExt : Respects precedes ys) : xs = ys := by
  by_cases equal : xs = ys
  · exact equal
  · obtain ⟨other, swap, perm, ext⟩ :=
      distinct_extensions_admit_swap precedes (px.symm.trans py) xExt yExt equal
    exact False.elim (noSwap xs other (allExtensions xs px xExt) swap
      (allExtensions other (px.trans perm) ext))

/-- Swapping neighboring distinct list entries changes exactly the two
corresponding rank positions. For permutations these are their unique ranks. -/
theorem idxOf_adjacent_exchange [BEq α] [LawfulBEq α]
    (pre post : List α) {a b : α} (distinct : a ≠ b) (x : α) :
    (pre ++ b :: a :: post).idxOf x = exchange pre.length ((pre ++ a :: b :: post).idxOf x) := by
  by_cases inPrefix : x ∈ pre
  · simp only [List.idxOf_append, inPrefix, if_true]
    have below := List.idxOf_lt_length inPrefix
    exact (exchange_other (by omega) (by omega)).symm
  · simp only [List.idxOf_append, inPrefix, if_false]
    by_cases first : x = a
    · subst x
      simp [List.idxOf_cons, beq_false_of_ne (Ne.symm distinct), Nat.add_comm]
    · by_cases second : x = b
      · subst x
        simp [List.idxOf_cons, beq_false_of_ne distinct, Nat.add_comm]
      · simp only [List.idxOf_cons, beq_false_of_ne (Ne.symm first),
          beq_false_of_ne (Ne.symm second), Bool.false_eq_true, cond_false]
        rw [exchange_other] <;> omega

/-- Translate directed cell edges to their rank pairs in a candidate order. -/
def rankPage [BEq α] (page : (α × α) → Prop) (order : List α) : Edge → Prop :=
  fun e => ∃ cells, page cells ∧ e = (order.idxOf cells.1, order.idxOf cells.2)

private theorem exchange_injective (t : Nat) {a b : Nat} (equal : exchange t a = exchange t b) :
    a = b := by
  have twice (v : Nat) : exchange t (exchange t v) = v := by
    by_cases low : v = t
    · simp [low]
    · by_cases high : v = t+1
      · simp [high]
      · rw [exchange_other low high, exchange_other low high]
  simpa only [twice] using congrArg (exchange t) equal

/-- Applying the rank lemma to lists makes every valid order of a perfect
page isolated under adjacent transposition. -/
theorem perfect_page_no_swap [BEq α] [LawfulBEq α] (page : (α × α) → Prop)
    {before after : List α} (matching : DisjointMatching (rankPage page before))
    (covers : ∀ rank, rank < before.length → ∃ e, rankPage page before e ∧ Touches e rank)
    (valid : Valid (rankPage page before) id) (swapped : AdjacentSwap before after) :
    ¬ Valid (rankPage page after) id := by
  intro validAfter
  obtain ⟨pre,a,b,post,ne,rfl,rfl⟩ := swapped
  let original := pre ++ a :: b :: post
  let next := pre ++ b :: a :: post
  let changeRank := exchange pre.length
  let move (e : Edge) : Edge := (changeRank e.1, changeRank e.2)
  have moveEdge {e : Edge} (he : rankPage page original e) : rankPage page next (move e) := by
    obtain ⟨cells, present, rfl⟩ := he
    refine ⟨cells, present, ?_⟩
    exact Prod.ext (idxOf_adjacent_exchange pre post ne cells.1).symm
      (idxOf_adjacent_exchange pre post ne cells.2).symm
  have transported : Valid (rankPage page original) changeRank := by
    constructor
    · intro e present
      exact validAfter.1 (move e) (moveEdge present)
    · intro e f ep fp distinct
      have stillDistinct : move e ≠ move f := by
        intro equal
        exact distinct (Prod.ext (exchange_injective _ (congrArg Prod.fst equal))
          (exchange_injective _ (congrArg Prod.snd equal)))
      exact validAfter.2 (move e) (move f) (moveEdge ep) (moveEdge fp) stillDistinct
  have length : original.length = pre.length + post.length + 2 := by
    simp [original]
    omega
  exact adjacent_swap_invalid (rankPage page original) matching valid pre.length
    (covers _ (by change _ < original.length; omega))
    (covers _ (by change _ < original.length; omega)) transported

/-- If every extension of a fixed precedence relation is valid on a
perfect matching page, the relation has at most one linear extension. -/
theorem perfect_page_one_extension [BEq α] [LawfulBEq α] (page : (α × α) → Prop)
    (precedes : α → α → Prop) (base : List α)
    (matching : ∀ order, List.Perm base order → DisjointMatching (rankPage page order))
    (covers : ∀ order, List.Perm base order → ∀ rank, rank < order.length →
      ∃ e, rankPage page order e ∧ Touches e rank)
    (allExtensions : ∀ order, List.Perm base order → Respects precedes order →
      Valid (rankPage page order) id)
    {xs ys : List α} (px : List.Perm base xs) (py : List.Perm base ys)
    (xExt : Respects precedes xs) (yExt : Respects precedes ys) : xs = ys := by
  let valid (order : List α) := List.Perm base order ∧ Valid (rankPage page order) id
  have noSwap : ∀ before after, valid before → AdjacentSwap before after → ¬ valid after :=
    fun before _ h swap other =>
      perfect_page_no_swap page (matching before h.1) (covers before h.1) h.2 swap other.2
  exact at_most_one_extension precedes valid noSwap base
    (fun order perm ext => ⟨perm, allExtensions order perm ext⟩) px py xExt yExt

/-- At even width every column belongs to a unique consecutive pair
(2k,2k+1). Using this independently in each row gives a perfect page. -/
theorem even_page_pair_unique (m column : Nat) (within : column < 2*m) :
    ∃ k, k < m ∧ (column = 2*k ∨ column = 2*k+1) ∧
      ∀ other, (column = 2*other ∨ column = 2*other+1) → other = k := by
  refine ⟨column/2, by omega, by omega, ?_⟩
  intro other covers
  omega

/-- The eight-column row orders used in the exponential lower bound. -/
def rowBlocks : List (List Nat) := [
  [0,1,2,5,4,3,6,7], [0,1,2,5,6,7,4,3],
  [0,5,4,1,2,3,6,7], [0,5,6,7,4,1,2,3]]

private def blockOK (order : List Nat) : Bool := Id.run do
  let atRank := fun (c : Nat) => order.idxOf c
  let hinges := List.range 7
  let expected := [true,true,true,false,false,true,true]
  let interval := fun c =>
    let x := atRank c
    let y := atRank (c+1)
    (min x y, max x y)
  return order.length == 8 && (List.range 8).all order.contains &&
    hinges.map (fun c => decide (atRank c < atRank (c+1))) == expected &&
    decide (atRank 0 < atRank 7) &&
    hinges.all (fun c =>
      let (a,b) := interval c
      (c%2 == 0 || [0,7].all (fun v => !(a < atRank v && atRank v < b))) &&
      hinges.all (fun d =>
        let (x,y) := interval d
        c%2 != d%2 || !(a < x && x < b && b < y)))

theorem four_exposed_row_blocks :
    rowBlocks.Nodup ∧ rowBlocks.length = 4 ∧ rowBlocks.all blockOK = true := by decide

end MapFolding.MatchingRigidity
