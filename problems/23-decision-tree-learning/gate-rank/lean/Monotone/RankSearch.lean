import Monotone.Weighted

/-!
A depth-limited version of the Ehrenfeucht--Haussler search with partial
labels. The stopping test and rank-zero separation test are parameters.
The function witnessing feasibility on a promise set need not be the
desired output or even monotone. No correct label is required at a cutoff.
-/
namespace CubeTree.RankSearch
open Tree Product

variable {I : Type}

abbrev Pins (I : Type) := List (I × Bool)
abbrev Stop (I : Type) := Pins I → ℕ → Option Bool
abbrev Rel (I : Type) := Word I → Bool → Prop

def agrees (p : Pins I) (x : Word I) : Prop :=
  ∀ z ∈ p, x z.1 = z.2

def state (P : Word I → Prop) (p : Pins I) : Word I → Prop :=
  fun x => P x ∧ agrees p x

def fixed (Q : Word I → Prop) (xs : List I) : Prop :=
  ∀ i, i ∉ xs → ∀ x, Q x → ∀ y, Q y → x i = y i

lemma add_pin {p : Pins I} {i : I} {v : Bool} {x : Word I} :
    agrees ((i,v)::p) x ↔ x i = v ∧ agrees p x := by
  simp [agrees]

lemma step_state (P : Word I → Prop) (p : Pins I) (i : I) (v : Bool) :
    state P ((i,v)::p) = slice (state P p) i v := by
  funext x
  apply propext
  change (P x ∧ agrees ((i,v)::p) x) ↔ (P x ∧ agrees p x) ∧ x i = v
  rw [add_pin]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩, h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

lemma increased {P : Word I → Prop} {g : Word I → Bool} {xs : List I} {k : ℕ}
    (locked : fixed P xs) (nonempty : xs ≠ [])
    (h : ∀ i ∈ xs, ∀ b, Hard (slice P i b) g (k+1)) :
    Hard P g (k+2) := by
  intro t
  induction t with
  | leaf z =>
    intro ok
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs nonempty
    have impossible := h i hi false (.leaf z) (fun x hx => ok x hx.1)
    simp [rank] at impossible
  | ask i a b ha hb =>
    intro ok
    rw [rank]
    obtain ⟨_,_,_⟩ := fork_bounds a.rank b.rank
    by_cases e : i ∈ xs
    · have l := h i e false a (by
        intro x hx
        simpa only [eval,hx.2,Bool.false_eq_true,ite_false] using ok x hx.1)
      have r := h i e true b (by
        intro x hx
        simpa only [eval,hx.2,ite_true] using ok x hx.1)
      omega
    · by_cases any : ∃ x, P x ∧ x i = true
      · obtain ⟨x,hx,ex⟩ := any
        have r := hb (by
          intro y hy
          have s := (locked i e y hy x hx).trans ex
          simpa only [eval,s,ite_true] using ok y hy)
        omega
      · have l := ha (by
          intro y hy
          have s : y i ≠ true := fun h => any ⟨y,hy,h⟩
          simpa only [eval,s,ite_false] using ok y hy)
        omega

/-- Choose the first successful low-budget subcall. -/
def select (trySide : I → Bool → Option (Tree I)) :
    List I → Option (I × Bool × Tree I)
| [] => none
| i::xs =>
  match trySide i false with
  | some t => some (i,false,t)
  | none =>
    match trySide i true with
    | some t => some (i,true,t)
    | none => select trySide xs

lemma selected {f : I → Bool → Option (Tree I)} {xs : List I} {i : I} {b : Bool} {t : Tree I}
    (h : select f xs = some (i,b,t)) : i ∈ xs ∧ f i b = some t := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [select] at h
    split at h
    · cases h
      exact ⟨List.mem_cons_self, by assumption⟩
    · split at h
      · cases h
        exact ⟨List.mem_cons_self, by assumption⟩
      · obtain ⟨m,e⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ m,e⟩

lemma missing {f : I → Bool → Option (Tree I)} {xs : List I}
    (h : select f xs = none) : ∀ i ∈ xs, ∀ b, f i b = none := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [select] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · intro i hi b
        rcases List.mem_cons.mp hi with rfl|m
        · cases b <;> assumption
        · exact ih h i m b

variable [DecidableEq I]

def remove (xs : List I) (i : I) := xs.filter fun j => decide (j ≠ i)

lemma fixed_child {P : Word I → Prop} {p : Pins I} {xs : List I}
    (h : fixed (state P p) xs) (i : I) (v : Bool) :
    fixed (state P ((i,v)::p)) (remove xs i) := by
  rw [step_state]
  intro j no x hx y hy
  by_cases e : j = i
  · exact e.symm ▸ (hx.2.trans hy.2.symm : x i = y i)
  · exact h j (fun m => no (by simp [remove,m,e])) x hx.1 y hy.1

abbrev Solver (I : Type) := ℕ → List I → Pins I → Option (Tree I)

def step (stop : Stop I) (recur : Solver I) (k : ℕ) (xs : List I) (p : Pins I) :
    Option (Tree I) :=
  match stop p (if xs.isEmpty then 0 else k) with
  | some b => some (.leaf b)
  | none =>
    match k with
    | 0 => none
    | l+1 =>
      match select (fun i v => recur l (remove xs i) ((i,v)::p)) xs with
      | none => none
      | some (i,v,a) =>
        match recur (l+1) (remove xs i) ((i,!v)::p) with
        | none => none
        | some b => some (if v then .ask i b a else .ask i a b)


def solve (stop : Stop I) : ℕ → Solver I
| 0 => fun _ _ _ => some (.leaf false)
| d+1 => step stop (solve stop d)

variable {P : Word I → Prop} {g : Word I → Bool} {stop : Stop I}
  {d k : ℕ} {xs : List I} {p : Pins I} {t : Tree I}

theorem infeasible (sep : ∀ q, stop q 0 = none → Live (state P q) g)
    (locked : fixed (state P p) xs) (no : solve stop d k xs p = none) :
    Hard (state P p) g (k+1) := by
  induction d generalizing k xs p with
  | zero => contradiction
  | succ d ih =>
    rw [solve] at no
    dsimp only [step] at no
    split at no
    · contradiction
    · rename_i absent
      by_cases e : xs = []
      · subst xs
        simp only [List.isEmpty_nil,ite_true] at absent
        obtain ⟨x,hx,ex⟩ := sep p absent true
        obtain ⟨y,hy,ey⟩ := sep p absent false
        have eq : x = y := funext (fun i => locked i (by simp) x hx y hy)
        rw [eq,ey] at ex
        contradiction
      cases k with
      | zero => exact live_hard (sep p (by simpa using absent))
      | succ k =>
        simp only at no
        split at no
        · rename_i miss
          refine increased locked e ?_
          intro i hi v
          rw [← step_state]
          exact ih (fixed_child locked i v) (missing miss i hi v)
        · rename_i i v a first
          split at no
          · rename_i side
            have h := ih (fixed_child locked i (!v)) side
            rw [step_state] at h
            exact fun u hu => h u (fun x hx => hu x hx.1)
          · contradiction

def Valid (R : Rel I) (d k : ℕ) (xs : List I) (p : Pins I) (t : Tree I) : Prop :=
  t.fresh ∧ (∀ i, i ∉ xs → t.omitBit i) ∧ t.rank ≤ k ∧ t.leaves ≤ 2^d ∧
  ∀ x, agrees p x → t.long x d = false → R x (t.eval x)

variable {R : Rel I}

omit [DecidableEq I] in
lemma leaf_valid (b : Bool)
    (ok : ∀ x, agrees p x → (leaf b : Tree I).long x d = false → R x b) :
    Valid R d k xs p (.leaf b) :=
  ⟨trivial,fun _ _ => trivial,Nat.zero_le _,Nat.one_le_pow d 2 (by decide),ok⟩

lemma join {i : I} {a b : Tree I} (mem : i ∈ xs)
    {l m : ℕ} (ok : fork l m ≤ k)
    (left : Valid R d l (remove xs i) ((i,false)::p) a)
    (right : Valid R d m (remove xs i) ((i,true)::p) b) :
    Valid R (d+1) k xs p (.ask i a b) := by
  obtain ⟨fa,oa,ra,sa,va⟩ := left
  obtain ⟨fb,ob,rb,sb,vb⟩ := right
  have no : i ∉ remove xs i := by simp [remove]
  refine ⟨⟨oa _ no,ob _ no,fa,fb⟩,?_,(fork_mono ra rb).trans ok,?_,?_⟩
  · intro j hj
    have ne : j ≠ i := fun eq => hj (eq.symm ▸ mem)
    have gone : j ∉ remove xs i := by simp [remove,hj]
    exact ⟨ne,oa j gone,ob j gone⟩
  · rw [leaves,pow_succ,Nat.mul_two]
    exact Nat.add_le_add sa sb
  · intro x hx low
    cases e : x i <;> simp only [long,eval,e,Bool.false_eq_true,ite_false,ite_true] at low ⊢
    · exact va x (add_pin.mpr ⟨e,hx⟩) low
    · exact vb x (add_pin.mpr ⟨e,hx⟩) low

theorem sound (cert : ∀ q j b, stop q j = some b → ∀ x, agrees q x → R x b)
    (yes : solve stop d k xs p = some t) : Valid R d k xs p t := by
  induction d generalizing k xs p t with
  | zero =>
    rw [solve] at yes
    cases yes
    exact leaf_valid _ (fun _ _ h => by contradiction)
  | succ d ih =>
    rw [solve] at yes
    dsimp only [step] at yes
    split at yes
    · rename_i b hb
      cases yes
      exact leaf_valid _ (fun x h _ => cert p _ b hb x h)
    · cases k with
      | zero => contradiction
      | succ k =>
        simp only at yes
        split at yes
        · contradiction
        · rename_i i v a first
          obtain ⟨mem,low⟩ := selected first
          have paid := ih low
          split at yes
          · contradiction
          · rename_i b high
            have other := ih high
            cases yes
            cases v
            · exact join mem (by unfold fork; split <;> omega) paid other
            · exact join mem (by unfold fork; split <;> omega) other paid

theorem search (sep : ∀ q, stop q 0 = none → Live (state P q) g)
    (cert : ∀ q j b, stop q j = some b → ∀ x, agrees q x → R x b)
    (locked : fixed (state P p) xs) (ref : Tree I) (rankOk : ref.rank ≤ k)
    (real : ∀ x, state P p x → ref.eval x = g x) :
    ∃ u, solve stop d k xs p = some u ∧ Valid R d k xs p u := by
  cases h : solve stop d k xs p with
  | none =>
    have n := infeasible sep locked h ref real
    omega
  | some u => exact ⟨u,rfl,sound cert h⟩

end CubeTree.RankSearch
