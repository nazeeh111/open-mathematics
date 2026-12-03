import CayleyPaths

namespace UniversalInvolutionGroup.CayleyTableUpper

open CayleyPaths

structure Table (n : Nat) where
  count : Nat
  next : Nat → Fin n → Nat
  rep : Nat → List (Fin n)
  height : Nat → Fin n → Nat
  rule : Nat → Fin n → Option (List (Fin n))

/-- Check a table path and require each traversed edge to have lower rank. -/
def checkTail (T : Table n) (cap : Nat) (start : Nat) (word : List (Fin n))
    (target : Nat) : Bool :=
  match word with
  | [] => start == target
  | s :: tail =>
    decide (start < T.count) && decide (T.height start s < cap) &&
      checkTail T cap (T.next start s) tail target

/-- A missing rule denotes a tree edge. Otherwise the rule supplies the
tail of a relator loop, beginning at the proposed destination. -/
def checkEdge (T : Table n) (u : Nat) (s : Fin n) : Bool :=
  let v := T.next u s
  decide (v < T.count) &&
    match T.rule u s with
    | none => T.rep u ++ [s] == T.rep v || T.rep v ++ [s] == T.rep u
    | some tail => checkTail T (T.height u s) v tail u

def Checked (T : Table n) : Prop :=
  ∀ u, u < T.count → ∀ s, checkEdge T u s = true

/-- Check a consecutive block so large reflected certificates can be
split into separately checked declarations. -/
def checkBlock (T : Table n) (start length : Nat) : Bool :=
  (List.range length).all (fun offset =>
    (List.finRange n).all (checkEdge T (start + offset)))

theorem edge_checked_of_block (T : Table n) {start length u : Nat}
    (checked : checkBlock T start length = true) (lower : start ≤ u)
    (upper : u < start + length) (s : Fin n) : checkEdge T u s = true := by
  have hoffset : u - start < length := by omega
  have hrow := List.all_eq_true.mp checked (u - start) (List.mem_range.mpr hoffset)
  have hmark : s ∈ List.finRange n := by
    apply List.mem_ofFn.mpr
    exact ⟨s, rfl⟩
  have h := List.all_eq_true.mp hrow s hmark
  rwa [Nat.add_sub_of_le lower] at h

def RulesSound (M : Model n A) (T : Table n) : Prop :=
  ∀ u s tail, u < T.count → T.rule u s = some tail →
    walk M M.one (s :: tail) = M.one

def value (M : Model n A) (T : Table n) (u : Nat) : A :=
  walk M M.one (T.rep u)

theorem walk_append (M : Model n A) (a : A) (left right : List (Fin n)) :
    walk M a (left ++ right) = walk M (walk M a left) right := by
  induction left generalizing a with
  | nil => rfl
  | cons s tail ih => exact ih (step M a s)

private theorem checkTail_sound (M : Model n A) (T : Table n) (cap : Nat)
    (earlier : ∀ u, u < T.count → ∀ s, T.height u s < cap →
      step M (value M T u) s = value M T (T.next u s))
    (start : Nat) (word : List (Fin n)) (target : Nat)
    (h : checkTail T cap start word target = true) :
    Path M (value M T start) word (value M T target) := by
  induction word generalizing start with
  | nil =>
    have he : start = target := by simpa [checkTail] using h
    subst target
    exact .nil
  | cons s tail ih =>
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons (earlier start h.1.1 s h.1.2) (ih _ h.2)

theorem edge_sound (M : Model n A) (T : Table n) (checked : Checked T)
    (rulesSound : RulesSound M T) (u : Nat) (hu : u < T.count) (s : Fin n) :
    step M (value M T u) s = value M T (T.next u s) := by
  have all : ∀ k u s, u < T.count → T.height u s = k →
      step M (value M T u) s = value M T (T.next u s) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a l ha hk
      have h := checked a ha l
      cases hr : T.rule a l with
      | none =>
        simp only [checkEdge, hr, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq] at h
        rcases h.2 with forward | backward
        · have hh := congrArg (walk M M.one) forward
          rwa [walk_append] at hh
        · apply reverseEdge M
          have hh := congrArg (walk M M.one) backward
          rwa [walk_append] at hh
      | some tail =>
        simp only [checkEdge, hr, Bool.and_eq_true, decide_eq_true_eq] at h
        have earlier : ∀ b, b < T.count → ∀ j, T.height b j < T.height a l →
            step M (value M T b) j = value M T (T.next b j) := by
          intro b hb j hj
          exact ih _ (hk ▸ hj) b j hb rfl
        exact missingEdge M (loop_of_identity M (rulesSound a l tail ha hr) _)
          (checkTail_sound M T _ earlier _ tail _ h.2)
  exact all _ u s hu rfl

private theorem next_bound (T : Table n) (checked : Checked T)
    (u : Nat) (hu : u < T.count) (s : Fin n) : T.next u s < T.count := by
  have h := checked u hu s
  unfold checkEdge at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem walk_cover (M : Model n A) (T : Table n) (checked : Checked T)
    (rulesSound : RulesSound M T) (u : Nat) (hu : u < T.count)
    (word : List (Fin n)) :
    ∃ v, v < T.count ∧ walk M (value M T u) word = value M T v := by
  induction word generalizing u with
  | nil => exact ⟨u, hu, rfl⟩
  | cons s tail ih =>
    obtain ⟨v, hv, he⟩ := ih (T.next u s) (next_bound T checked u hu s)
    refine ⟨v, hv, ?_⟩
    rw [walk, edge_sound M T checked rulesSound u hu s, he]

theorem walk_reverse (M : Model n A) (u : A) (word : List (Fin n)) :
    walk M (walk M u word) word.reverse = u := by
  induction word generalizing u with
  | nil => rfl
  | cons s tail ih =>
    rw [List.reverse_cons, walk_append]
    change step M (walk M (walk M (step M u s) tail) tail.reverse) s = u
    rw [ih, step_step]

theorem walk_one_reverse (M : Model n A) (word : List (Fin n)) :
    walk M M.one word.reverse = M.inv (walk M M.one word) := by
  let x := walk M M.one word
  let y := walk M M.one word.reverse
  have h : M.mul x y = M.one := by
    have hp := walk_mul M x M.one word.reverse
    rw [M.mulOne] at hp
    exact hp.symm.trans (walk_reverse M M.one word)
  have hh := congrArg (M.mul (M.inv x)) h
  rw [← M.assoc, M.invMul, M.oneMul, M.mulOne] at hh
  exact hh

/-- Flatten group syntax to a word in the involutive marks. Inversion is
word reversal, since each individual mark is its own inverse. -/
def flatten : Term n → List (Fin n)
  | .one => []
  | .gen s => [s]
  | .mul x y => flatten x ++ flatten y
  | .inv x => (flatten x).reverse

theorem flatten_eval (M : Model n A) (t : Term n) :
    walk M M.one (flatten t) = eval M t := by
  induction t with
  | one => rfl
  | gen s => exact M.oneMul _
  | mul x y hx hy =>
    rw [flatten, walk_append, hx]
    have h := walk_mul M (eval M x) M.one (flatten y)
    rw [M.mulOne, hy] at h
    exact h
  | inv x hx => rw [flatten, walk_one_reverse, hx]; rfl

private theorem eval_canonical (t : Term n) : eval (canonical n) t = mk t := by
  induction t with
  | one => rfl
  | gen => rfl
  | mul a b ha hb =>
    change mul (eval (canonical n) a) (eval (canonical n) b) = mk (.mul a b)
    rw [ha, hb]
    rfl
  | inv a ha =>
    change inv (eval (canonical n) a) = mk (.inv a)
    rw [ha]
    rfl

/-- Enumerated normal forms. Duplicates are harmless for an upper bound. -/
def normalForms (T : Table n) : List (Universal n) :=
  (List.range T.count).map (value (canonical n) T)

theorem mem_normalForms (T : Table n) (checked : Checked T)
    (rulesSound : RulesSound (canonical n) T) (positive : 0 < T.count)
    (root : T.rep 0 = []) (x : Universal n) : x ∈ normalForms T := by
  refine Quotient.inductionOn x ?_
  intro t
  obtain ⟨v, hv, he⟩ := walk_cover (canonical n) T checked rulesSound 0 positive (flatten t)
  have hroot : value (canonical n) T 0 = (canonical n).one := by
    simp only [value, root, walk]
  rw [hroot, flatten_eval] at he

  exact List.mem_map.mpr ⟨v, List.mem_range.mpr hv, (he.symm.trans (eval_canonical t))⟩

theorem normalForms_length (T : Table n) : (normalForms T).length = T.count := by
  simp [normalForms]

theorem surjective_normalForm (T : Table n) (checked : Checked T)
    (rulesSound : RulesSound (canonical n) T) (positive : 0 < T.count)
    (root : T.rep 0 = []) (x : Universal n) :
    ∃ i : Fin T.count, value (canonical n) T i = x := by
  obtain ⟨u, hu, he⟩ := List.mem_map.mp (mem_normalForms T checked rulesSound positive root x)
  exact ⟨⟨u, List.mem_range.mp hu⟩, he⟩

end UniversalInvolutionGroup.CayleyTableUpper
