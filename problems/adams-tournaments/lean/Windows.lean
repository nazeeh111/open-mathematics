import Std

/-!
A standalone Lean 4 check of the triangle comparison. The two distinguished
vertices x,y are separate from the residual labels. The list of residual
vertices is the finite domain. The edge from x to y is the only result
that changes. The counting convention below roots each cycle once.

Also included are the endpoint count on an orbit, the two inequalities
used to clip the score interval, and the cancellation of column shifts
in the swap test. No external library or generated proof data are needed.
-/
namespace Adam.Windows

variable {α : Type} [DecidableEq α]

/-- A tournament on the residual labels, together with the wins of x and y.
The two incident rows are defined on the residual labels only. -/
structure Game (α : Type) where
  vertices : List α
  distinct : vertices.Nodup
  beats : α → α → Bool
  irrefl : ∀ a ∈ vertices, beats a a = false
  orient : ∀ a ∈ vertices, ∀ b ∈ vertices, a ≠ b → beats a b = !beats b a
  x : α → Bool
  y : α → Bool

abbrev Word (α : Type) := α × List α

def letters (w : Word α) := w.1 :: w.2

def last (w : Word α) : α := (letters w).getLast (by simp [letters])

def tails (V : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => V.flatMap fun a => (tails V n).map (a :: ·)

def follows (A : α → α → Bool) (a : α) : List α → Bool
  | [] => true
  | b :: bs => A a b && follows A b bs

/-- All simple directed paths with a prescribed number of steps. -/
def paths (A : α → α → Bool) (V : List α) (n : Nat) : List (Word α) :=
  (V.flatMap fun a => (tails V n).map fun t => (a,t)).filter
    (fun w => decide (letters w).Nodup && follows A w.1 w.2)

/-- All nonempty paths, separating the singleton contribution. -/
def words (A : α → α → Bool) (V : List α) :=
  (V.map fun a => (a,([] : List α))) ++
    ((List.range (V.length - 1)).flatMap fun i => paths A V (i+1))

def closeOne (out : α → Bool) (w : Word α) :=
  !w.2.isEmpty && out w.1 && !(out (last w))

/-- Count the cycles internal to the residual tournament, rooted at
the first of their labels in V. The remaining word has at least two
letters. -/
def inside (A : α → α → Bool) : List α → Nat
  | [] => 0
  | a :: V => (words A V).countP (closeOne (A a)) + inside A V

def via (p q : α → Bool) (w : Word α) := p w.1 && !(q (last w))

def separate (w v : Word α) :=
  (letters w).all fun i => decide (i ∉ letters v)

/-- Cycles avoiding the changed pair as a step. They use neither
new vertex, only x, only y, or both with a nonempty path in each gap.
The last class is rooted at x, with the x-to-y gap listed first. -/
def unchanged (G : Game α) :=
  let W := words G.beats G.vertices
  inside G.beats G.vertices + W.countP (closeOne G.x) + W.countP (closeOne G.y) +
    (W.flatMap (fun w => W.map (w, ·))).countP (fun z =>
      separate z.1 z.2 && via G.x G.y z.1 && via G.y G.x z.2)

/-- In the final class, root at the changed step itself. A path from y
back to x uses a nonempty residual word and closes the old step. -/
def total (G : Game α) (reversed : Bool) :=
  unchanged G + (words G.beats G.vertices).countP
    (if reversed then via G.x G.y else via G.y G.x)

def returns (G : Game α) := G.vertices.countP fun z => G.y z && !(G.x z)

/-- Triangle counts at the two arcs of a putative shortcut x,s,y. -/
def leftLoad (G : Game α) (s : α) :=
  G.vertices.countP fun z => G.beats s z && !(G.x z)

def rightLoad (G : Game α) (s : α) :=
  G.vertices.countP fun z => G.y z && G.beats z s

private theorem coverCount {β : Type} (P Q R : β → Bool) (V : List β)
    (h : ∀ a ∈ V, P a = true → Q a = true ∨ R a = true) :
    V.countP P ≤ V.countP Q + V.countP R := by
  induction V with
  | nil => simp
  | cons a V ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have ha := h a (by simp)
    simp only [List.countP_cons]
    split <;> split <;> split <;> first | omega | grind

omit [DecidableEq α] in
theorem shortcutCover (G : Game α) (s : α) (hs : s ∈ G.vertices)
    (_hx : G.x s = true) (hy : G.y s = false) :
    returns G ≤ leftLoad G s + rightLoad G s := by
  apply coverCount
  intro z hz hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr ⊢
  have hne : s ≠ z := by
    intro eq
    subst z
    simp [hy] at hr
  have ho := G.orient s hs z hz hne
  cases h : G.beats z s <;> simp [ho, h, hr.1, hr.2]

omit [DecidableEq α] in
private theorem tail_subset (V : List α) (n : Nat) (t : List α)
    (h : t ∈ tails V n) : ∀ z ∈ t, z ∈ V := by
  induction n generalizing t with
  | zero => simp [tails] at h; subst t; simp
  | succ n ih =>
    simp only [tails, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, l, hl, rfl⟩ := h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · exact ih l hl z hz

private theorem endpoints {A : α → α → Bool} {V : List α} {n : Nat}
    (w : Word α) (h : w ∈ paths A V n) : w.1 ∈ V ∧ last w ∈ V := by
  have f := (List.mem_filter.mp h).1
  simp only [List.mem_flatMap, List.mem_map] at f
  obtain ⟨a, ha, l, hl, rfl⟩ := f
  refine ⟨ha, ?_⟩
  have hmem : last (a,l) ∈ a :: l := List.getLast_mem (l := a :: l) (by simp)
  rcases List.mem_cons.mp hmem with h' | h'
  · exact h'.symm ▸ ha
  · exact tail_subset V n l hl _ h'

private theorem monoCount {β : Type} (P Q : β → Bool) (V : List β)
    (h : ∀ a ∈ V, P a = true → Q a = true) : V.countP P ≤ V.countP Q := by
  simpa using coverCount P Q (fun _ => false) V
    (fun a ha hp => Or.inl (h a ha hp))

/-- No shortcut gives a lengthwise inequality on all closing paths. -/
theorem noShortcutLength (G : Game α)
    (h : ∀ z ∈ G.vertices, G.x z = true → G.y z = true) (n : Nat) :
    (paths G.beats G.vertices n).countP (via G.x G.y) ≤
    (paths G.beats G.vertices n).countP (via G.y G.x) := by
  apply monoCount
  intro w hw hg
  obtain ⟨hf, hl⟩ := endpoints w hw
  simp only [via, Bool.and_eq_true, Bool.not_eq_true'] at hg ⊢
  have h₁ := h w.1 hf hg.1
  have h₂ := h (last w) hl
  grind

theorem noShortcutTotal (G : Game α)
    (h : ∀ z ∈ G.vertices, G.x z = true → G.y z = true) :
    total G true + returns G ≤ total G false := by
  let W := (List.range (G.vertices.length-1)).flatMap
    (fun i => paths G.beats G.vertices (i+1))
  have longer : W.countP (via G.x G.y) ≤ W.countP (via G.y G.x) := by
    apply monoCount
    intro w hw hg
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
    obtain ⟨hf, hl⟩ := endpoints w hi
    simp only [via, Bool.and_eq_true, Bool.not_eq_true'] at hg ⊢
    have h₁ := h w.1 hf hg.1
    have h₂ := h (last w) hl
    grind
  have shorter : (G.vertices.map fun a => (a, ([] : List α))).countP (via G.x G.y) = 0 := by
    apply List.countP_eq_zero.mpr
    intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    have step := h a ha
    simp [via, last, letters]
    grind
  have one : (G.vertices.map fun a => (a, ([] : List α))).countP (via G.y G.x) =
      returns G := by
    rw [List.countP_map]
    rfl
  simp only [total, Bool.false_eq_true, if_true, if_false, words, List.countP_append,
    shorter, one]
  dsimp [W] at longer
  omega

/-- The hypotheses look only at the two loads of each possible
shortcut, so it suffices in particular to bound all other loads. -/
theorem halfCriterion (G : Game α) (hr : 0 < returns G)
    (small : ∀ s ∈ G.vertices, G.x s = true → G.y s = false →
      2 * leftLoad G s < returns G ∧ 2 * rightLoad G s < returns G) :
    total G true < total G false := by
  have h : ∀ z ∈ G.vertices, G.x z = true → G.y z = true := by
    intro s hs hx
    cases hy : G.y s with
    | true => rfl
    | false =>
      obtain ⟨ha, hb⟩ := small s hs hx hy
      have hc := shortcutCover G s hs hx hy
      omega
  have hle := noShortcutTotal G h
  omega

/-- In a family of paths let true mean that a label is beaten by y.
The complementary row of x beats precisely the other labels. -/
def bothA (a : α → Bool) (w : Word α) := a w.1 && a (last w)
def bothB (a : α → Bool) (w : Word α) := !(a w.1) && !(a (last w))

omit [DecidableEq α] in
theorem endpointBalance (A : α → Bool) (W : List (Word α)) :
    W.countP (bothB A) + (W.map Prod.fst).countP A + (W.map last).countP A =
    W.length + W.countP (bothA A) := by
  induction W with
  | nil => simp
  | cons w t ih =>
    simp only [List.map_cons, List.countP_cons, List.length_cons, bothA, bothB] at ih ⊢
    simp only [List.countP_map] at ih
    have bits (v : Bool) : v = false ∨ v = true := by cases v <;> simp
    rcases bits (A w.1) with h|h <;> rcases bits (A (last w)) with l|l <;>
      simp [h, l] <;> omega

omit [DecidableEq α] in
theorem orbitChange (V : List α) (A : α → Bool) (W : List (Word α))
    (h : V.length = 2 * V.countP A + 1)
    (hf : (W.map Prod.fst).Perm V) (hl : (W.map last).Perm V) :
    W.countP (bothB A) = W.countP (bothA A) + 1 := by
  have e := endpointBalance A W
  have len := hf.length_eq
  rw [List.length_map] at len
  rw [hf.countP_eq A, hl.countP_eq A] at e
  omega

/- A positive drop between two rows of a finite matrix forces two
usable links in adjacent rows. The next column permutation π need only
reorder the columns. Incorrect endpoint links are handled in the paper. -/
section Matrix
variable {β : Type}

theorem positiveDrop (V : List β) (π : β → β) (cyclic : (V.map π).Perm V)
    (row : Nat → β → Bool) (n : Nat)
    (h : V.countP (row n) < V.countP (row 0)) :
    ∃ i, i < n ∧ ∃ w ∈ V, row i (π w) = true ∧ row (i+1) w = false := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | succ n ih =>
    by_cases h₁ : V.countP (row n) < V.countP (row 0)
    · obtain ⟨i, hi, p⟩ := ih h₁
      exact ⟨i, by omega, p⟩
    refine ⟨n, Nat.lt_succ_self n, ?_⟩
    apply Classical.byContradiction
    intro bad
    have none : ∀ b ∈ V, row n (π b) = true → row (n+1) b ≠ false := by
      intro b hb hx hy
      exact bad ⟨b,hb,hx,hy⟩
    have h₂ : V.countP (row n ∘ π) ≤ V.countP (row (n+1)) := by
      apply monoCount
      intro b hb hnb
      specialize none b hb hnb
      grind
    have hp := cyclic.countP_eq (row n)
    rw [List.countP_map] at hp
    omega
end Matrix

/-- Arithmetic for the clip after doubling every half-integral score.
Only the triangle's two other directed edges are needed. -/
theorem scoreWindow (x y z gap : Int) (hxy : y-x ≤ gap)
    (hyz : z-y ≤ gap) (hzx : x-z ≤ gap) :
    x-gap ≤ z ∧ z ≤ y+gap ∧ (y+gap)-(x-gap) ≤ 3*gap := by
  omega

/-- Size bound when at most two cover sets, each of size 2k,
are added to an interval of length at most 3g+4k+4. -/
theorem clipCost (k g a b cnt : Nat)
    (len : b-a ≤ 3*g+4*k+4) (hits : cnt ≤ b-a+2*k+2*k) :
    cnt ≤ 3*g+8*k+4 := by
  omega

/-- The exponents in the quantitative contradiction, in binary logs. -/
theorem budget (r d : Nat) (h : 11000+5*d ≤ r*r) :
    20*r*r+4070*r+209000+100*d < r*(40*r+4070) := by
  rw [Nat.mul_add, Nat.mul_left_comm r 40 r, Nat.mul_assoc 20 r r, Nat.mul_comm r 4070]
  omega

def four : Game Nat where
  vertices := [0, 3]
  distinct := by decide
  beats a b := a == 3 && b == 0
  irrefl := by simp
  orient := by simp
  x _ := false
  y _ := true

/-- On the guide's example x=B, y=C, A=0 and D=3. -/
theorem fourRecount :
    total four false = 3 ∧ total four true = 0 ∧ returns four = 2 := by
  decide +kernel

#print axioms shortcutCover
#print axioms noShortcutLength
#print axioms noShortcutTotal
#print axioms halfCriterion
#print axioms endpointBalance
#print axioms orbitChange
#print axioms positiveDrop
#print axioms scoreWindow
#print axioms clipCost
#print axioms budget
#print axioms fourRecount

end Adam.Windows
