import Monotone.Rank

/-! Cost of a designated output. Leaves of that color start with rank one.
Other leaves start at zero. No constants or repeated queries need special conventions. -/
namespace CubeTree
namespace Tree

variable {I : Type}

def reward (v : Bool) : Tree I → ℕ
| .leaf b => if b = v then 1 else 0
| .ask _ a b => fork (a.reward v) (b.reward v)

theorem window (t : Tree I) (v : Bool) :
    t.rank ≤ t.reward v ∧ t.reward v ≤ t.rank + 1 := by
  induction t with
  | leaf b => simp only [reward,rank]; split <;> omega
  | ask i a b ha hb =>
    rw [reward, rank]
    exact ⟨fork_mono ha.1 hb.1, (fork_mono ha.2 hb.2).trans (fork_plus _ _ _).le⟩

theorem paid (t : Tree I) (x : I → Bool) (v : Bool) (h : t.eval x = v) :
    1 ≤ t.reward v := by
  cases t with
  | leaf b => simp only [eval] at h; simp [reward,h]
  | ask i a b =>
    rw [reward]
    obtain ⟨_,_,_⟩ := fork_bounds (a.reward v) (b.reward v)
    omega

/-- Two additional bits. -/
abbrev Plus (I : Type) := Sum I Bool

def extend (x : I → Bool) (y : Bool → Bool) : Plus I → Bool := Sum.elim x y

def project (y : Bool → Bool) : Tree (Plus I) → Tree I
| .leaf b => .leaf b
| .ask (.inl i) a b => .ask i (a.project y) (b.project y)
| .ask (.inr j) a b => if y j then b.project y else a.project y

lemma projected (t : Tree (Plus I)) (y : Bool → Bool) (x : I → Bool) :
    (t.project y).eval x = t.eval (extend x y) := by
  induction t with
  | leaf => rfl
  | ask i a b ha hb =>
    cases i with
    | inl => simp [project,eval,extend,ha,hb]
    | inr j => cases e : y j <;> simp [project,eval,extend,ha,hb,e]

lemma price_project (t : Tree (Plus I)) (y : Bool → Bool) (v : Bool) :
    (t.project y).reward v ≤ t.reward v := by
  induction t with
  | leaf => exact le_rfl
  | ask i a b ha hb =>
    cases i with
    | inl => exact fork_mono ha hb
    | inr j =>
      obtain ⟨l,r,_⟩ := fork_bounds (a.reward v) (b.reward v)
      rw [project,reward]; split
      · exact hb.trans r
      · exact ha.trans l

def valve (v : Bool) (b : Bool) (y : Bool → Bool) : Bool :=
  if y false = v ∨ y true = v then b else !v

lemma valve_fix (v z j : Bool) :
    let y := fun k => if k = j then z else v
    y j = z ∧ ∀ b, valve v b y = b := by
  cases j <;> simp [valve]

variable {P : (I → Bool) → Prop} {f : (I → Bool) → Bool} {v : Bool}

def pays (f : (I → Bool) → Bool) (P : (I → Bool) → Prop) (v : Bool) (r : ℕ) :=
  ∃ a : Tree I, (∀ x, P x → a.eval x = f x) ∧ a.reward v + 1 ≤ r

lemma merge (i : I) (a b : ℕ)
    (ha : ∀ x, P x → x i = false → f x = v → pays f (fun x => P x ∧ x i = false) v a)
    (hb : ∀ x, P x → x i = true → f x = v → pays f (fun x => P x ∧ x i = true) v b)
    (ex : ∃ x, P x ∧ f x = v) : pays f P v (fork a b) := by
  classical
  have half (w : Bool) (r : ℕ)
      (step : ∀ x, P x → x i = w → f x = v → pays f (fun x => P x ∧ x i = w) v r) :
      ∃ t : Tree I, (∀ x, P x → x i = w → t.eval x = f x) ∧
        (1 ≤ t.reward v → t.reward v + 1 ≤ r) := by
    by_cases h : ∃ x, P x ∧ x i = w ∧ f x = v
    · obtain ⟨x,p,c,d⟩ := h
      obtain ⟨t,s,cost⟩ := step x p c d
      exact ⟨t,fun y py e => s y ⟨py,e⟩,fun _ => cost⟩
    · refine ⟨.leaf (!v), ?_, ?_⟩
      · intro x px e
        have ne : f x ≠ v := fun d => h ⟨x,px,e,d⟩
        cases z : f x <;> cases v <;> simp_all [eval]
      · cases v <;> simp [reward]
  obtain ⟨s,hs,sa⟩ := half false a ha
  obtain ⟨t,ht,tb⟩ := half true b hb
  refine ⟨.ask i s t,?_,?_⟩
  · intro x px
    cases e : x i
    · simpa [eval,e] using hs x px e
    · simpa [eval,e] using ht x px e
  have some : 1 ≤ s.reward v ∨ 1 ≤ t.reward v := by
    obtain ⟨x,hx,k⟩ := ex
    cases e : x i
    · exact Or.inl (paid s x v ((hs x hx e).trans k))
    · exact Or.inr (paid t x v ((ht x hx e).trans k))
  rw [reward]
  unfold fork
  split <;> split <;> omega

/-- From any tree for f AND (y OR z) extract one for f with strictly
smaller positive reward. The other color gives the dual statement. -/
theorem valve_cost (t : Tree (Plus I)) (ex : ∃ x, P x ∧ f x = v)
    (ok : ∀ x y, P x → t.eval (extend x y) = valve v (f x) y) :
    pays f P v (t.reward v) := by
  induction t generalizing P with
  | leaf b =>
    obtain ⟨x,px,h⟩ := ex
    have lo := ok x (fun _ => false) px
    have hi := ok x (fun _ => true) px
    cases v <;> simp_all [valve,eval]
  | ask j s t ihs iht =>
    cases j with
    | inl i =>
      rw [reward]
      refine merge i _ _ ?_ ?_ ex
      · intro x hx e v'
        refine ihs ⟨x,⟨hx,e⟩,v'⟩ ?_
        intro z y hz
        simpa [eval,extend,hz.2] using ok z y hz.1
      · intro x hx e v'
        refine iht ⟨x,⟨hx,e⟩,v'⟩ ?_
        intro z y hz
        simpa [eval,extend,hz.2] using ok z y hz.1
    | inr i =>
      rw [reward]
      obtain ⟨_,_,h⟩ := fork_bounds (s.reward v) (t.reward v)
      have choose (w : Bool) (u : Tree (Plus I)) (path : u = if w then t else s)
          (small : u.reward v < fork (s.reward v) (t.reward v)) :
          pays f P v (fork (s.reward v) (t.reward v)) := by
        let y := fun k => if k = i then w else v
        have hy : y i = w := (valve_fix v w i).1
        refine ⟨u.project y,?_, Nat.succ_le_of_lt (lt_of_le_of_lt (price_project u y v) small)⟩
        intro x px
        rw [projected]
        have q := ok x y px
        rw [(valve_fix v w i).2] at q
        cases w <;> simpa [path, eval, extend,hy] using q
      exact h.elim (choose false s rfl) (choose true t rfl)

end Tree
end CubeTree
