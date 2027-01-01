import Direct.RepeatSeed

/-!
# Forks on paths in ordinary decision trees

A frame records a query, its answer, the opposite subtree and whether
the simulation marked this ancestor. A route is a literal descent in
the given tree. In particular two equal subtrees in different positions
count separately.
-/

open UniformBarrier Direct.Repetition.Seed
namespace Direct.Repetition.Mark

variable {I : Type} {t u l r : DT I} {i k : I} {x : Input I}

def child (l r : DT I) (b : Bool) : DT I := if b then r else l

theorem run_ask (i : I) (l r : DT I) (x : Input I) :
    (Tree.ask i l r).run x = (child l r (x i)).run x := by
  cases e : x i <;> simp [Tree.run,child,e]

structure Frame (I : Type) where
  bit : I
  answer : Bool
  sibling : DT I
  marked : Bool

/-- The marks are arbitrary. The query, answer and sibling are checked
at each step. -/
inductive Route : DT I → List (Frame I) → DT I → Prop
  | here (t : DT I) : Route t [] t
  | step {i : I} {l r u : DT I} {p : List (Frame I)} (b m : Bool)
      (tail : Route (child l r b) p u) :
      Route (.ask i l r) (⟨i,b,child l r (!b),m⟩ :: p) u

variable {p : List (Frame I)} {a : Frame I}

def Follows (x : Input I) : List (Frame I) → Prop
  | [] => True
  | a :: p => x a.bit = a.answer ∧ Follows x p

theorem Route.run (path : Route t p u) (hx : Follows x p) :
    t.run x = u.run x := by
  induction path with
  | here => rfl
  | @step i l r u p b m _ ih =>
    have e : x i = b := hx.1
    rw [run_ask,e]
    exact ih hx.2

variable [DecidableEq I]

theorem fresh_child (fr : Fresh (.ask i l r)) (b : Bool) :
    count i (child l r b) = 0 ∧ Fresh (child l r b) := by
  cases b
  · exact ⟨fr.1,fr.2.2.1⟩
  · exact ⟨fr.2.1,fr.2.2.2⟩

theorem Route.frame_pos (path : Route t p u) (mem : a ∈ p) : 0 < count a.bit t := by
  induction path with
  | here => simp at mem
  | @step i l r u p b m _ ih =>
    rw [count]
    rcases List.mem_cons.mp mem with eq|h
    · subst a
      simp
    · have pos := ih h
      cases b <;> simp only [child,Bool.false_eq_true,if_false,if_true] at pos <;> omega

/-- Flip just one bit, always relative to the original word. -/
def flip (i : I) (x : Input I) : Input I := fun j => if j = i then !(x j) else x j

/-- Freshness keeps all earlier answers intact until the selected
ancestor. The flipped word enters its actual sibling. -/
theorem Route.run_flip (path : Route t p u) (fr : Fresh t) (hx : Follows x p)
    (mem : a ∈ p) : t.run (flip a.bit x) = a.sibling.run (flip a.bit x) := by
  induction path with
  | here => simp at mem
  | @step i l r u p b m tail ih =>
    have e : x i = b := hx.1
    obtain ⟨free,sub⟩ := fresh_child fr b
    rw [run_ask]
    rcases List.mem_cons.mp mem with eq|h
    · subst a
      simp [flip,e]
    · have off : i ≠ a.bit := by
        intro eq
        have pos := tail.frame_pos h
        rw [eq] at free
        omega
      have same : flip a.bit x i = b := by simp [flip,off,e]
      rw [same]
      exact ih sub hx.2 h

/-- Raw answers on the route, excluding any side tests in the simulation. -/
def raw : List (Frame I) → Face I
  | [] => ∅
  | a :: p => insert (a.bit,a.answer) (raw p)

theorem fits_join (p : List (Frame I)) (A : Face I) (x : Input I) :
    Fits (raw p ∪ A) x ↔ Follows x p ∧ Fits A x := by
  induction p with
  | nil => simp [raw,Follows]
  | cons a p ih =>
    simp only [raw,Finset.insert_union,fits_insert,ih,Follows,and_assoc]

/-- Count the ancestors whose other child contains a k query. -/
def forks (k : I) : List (Frame I) → ℕ
  | [] => 0
  | a :: p => (if 0 < count k a.sibling then 1 else 0) + forks k p

/-- Extend a specific occurrence below the prefix to one in the full
tree. Its isolator acquires exactly one new pin at every fork. -/
theorem Route.lift (path : Route t p u) (fr : Fresh t) (w : Occ k u) :
    ∃ v : Occ k t, v.isolator.card = forks k p + w.isolator.card ∧
      v.path = raw p ∪ w.path := by
  induction path with
  | here => exact ⟨w,by simp [forks],by simp [raw]⟩
  | @step i l r u p b m _ ih =>
    obtain ⟨free,sub⟩ := fresh_child fr b
    obtain ⟨v,size,fits⟩ := ih sub w
    cases b
    · refine ⟨.left i r v,?_,?_⟩
      · by_cases h : count k r = 0
        · simp [Occ.isolator,h,forks,child,size]
        · simp [Occ.isolator,h,forks,child,Nat.pos_of_ne_zero h,v.new_pin free,size,
            Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
      · simp only [Occ.path,raw,Finset.insert_union,fits]
    · refine ⟨.right i l v,?_,?_⟩
      · by_cases h : count k l = 0
        · simp [Occ.isolator,h,forks,child,size]
        · simp [Occ.isolator,h,forks,child,Nat.pos_of_ne_zero h,v.new_pin free,size,
            Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
      · simp only [Occ.path,raw,Finset.insert_union,fits]

/-- The same bound on isolators used by the seed and leaf estimates. -/
def HeightLE (t : DT I) (h : ℕ) : Prop :=
  ∀ k, ∀ v : Occ k t, v.isolator.card ≤ h

theorem height_of_read {n : ℕ} (read : ∀ k, count k t ≤ n) : HeightLE t (n - 1) := by
  intro k v
  have h := v.card_lt_count.trans_le (read k)
  omega

theorem height_exists (t : DT I) : ∃ h, HeightLE t h := by
  refine ⟨t.leaves - 1,height_of_read ?_⟩
  intro k
  suffices count k t < t.leaves from this.le
  induction t with
  | leaf => simp [count,Tree.leaves]
  | ask i l r hl hr =>
    rw [count,Tree.leaves]
    split <;> omega

open scoped Classical

/-- The maximum isolator size over all occurrences, or zero on a leaf. -/
noncomputable def height (t : DT I) : ℕ := Nat.find (height_exists t)

theorem height_spec (t : DT I) : HeightLE t (height t) := Nat.find_spec (height_exists t)

theorem height_le_read {n : ℕ} (read : ∀ k, count k t ≤ n) :
    height t ≤ n - 1 := Nat.find_min' (height_exists t) (height_of_read read)

end Direct.Repetition.Mark
