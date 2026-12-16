import Std

/-!
The universal quantifier over turns and rooted binary side branches in the
spine test. The geometric reduction to this test is in the paper.
-/
namespace StarSpine

inductive Branch
  | leaf
  | node (a b : Branch)
deriving DecidableEq
open Branch

def leaves : Branch → Nat
  | leaf => 1
  | node l r => leaves l + leaves r

/-- No triangle below this attachment has two child triangles. -/
def strip : Branch → Prop
  | leaf => True
  | node l r => (l = leaf ∨ r = leaf) ∧ strip l ∧ strip r

theorem positive (t : Branch) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | node a b _ _ => simp only [leaves]; omega

theorem short (t : Branch) (h : leaves t ≤ 3) : strip t := by
  induction t with
  | leaf => trivial
  | node l r il ir =>
    have := positive l
    have := positive r
    simp only [leaves] at h
    refine ⟨?_,il (by omega),ir (by omega)⟩
    cases l with
    | leaf => exact Or.inl rfl
    | node u v =>
      cases r with
      | leaf => exact Or.inr rfl
      | node w z =>
        have := positive u
        have := positive v
        have := positive w
        have := positive z
        simp only [leaves] at h
        omega

abbrev Turn := Bool × Branch
abbrev Word := List Turn
def size (w : Word) (b : Bool) : Nat :=
  (w.map fun t => if t.1 = b then leaves t.2 else 0).sum

def plain (w : Word) := ∀ t ∈ w, strip t.2

/-- An interval of equal turns containing the projected roots and all
non-strip side branches. Indices are zero-based. -/
def run (w : Word) (i j : Nat) : Prop :=
  ∃ (l u : Nat) (b : Bool), l ≤ i ∧ j ≤ u ∧
    ∀ (k : Nat) (t : Turn), w[k]? = some t →
      ((l ≤ k ∧ k ≤ u) → t.1 = b) ∧ (¬ strip t.2 → l ≤ k ∧ k ≤ u)

def feasible (w : Word) (i j : Nat) :=
  run w i j ∨ (plain w ∧ w.length % 2 = 0)

/-- The flag permits two consecutive projections (an aligned diagonal)
in addition to a single projection. -/
def universal (allow : Bool) (a b : Nat) :=
  ∀ w : Word, size w false = a → size w true = b →
    ∀ i j : Nat, i ≤ j → j ≤ i + (if allow then 1 else 0) →
      j < w.length → feasible w i j

theorem both (w : Word) :
    w.length ≤ size w false + size w true := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons t w ih =>
    have := positive t.2
    cases h : t.1 <;> simp [size,h] at * <;> omega

theorem within (w : Word) (t : Turn) (mem : t ∈ w) :
    leaves t.2 ≤ size w t.1 := by
  induction w with
  | nil => contradiction
  | cons s w ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst s; simp [size]
    · have := ih h
      simp only [size,List.map_cons,List.sum_cons] at *
      omega

theorem allStrip (w : Word) (a : size w false ≤ 3) (b : size w true ≤ 3) :
    plain w := by
  intro t h
  have u := within w t h
  apply short
  cases z : t.1 <;> rw [z] at u <;> omega

theorem uniform (w : Word) (b : Bool) (h : size w b = 0)
    (i j : Nat) (hj : j < w.length) : run w i j := by
  refine ⟨0,w.length,!b, Nat.zero_le _,Nat.le_of_lt hj,?_⟩
  intro k t ht
  have h1 := within w t (List.mem_of_getElem? ht)
  have h2 := positive t.2
  have hk : k < w.length := by
    apply Classical.byContradiction
    intro hc
    rw [List.getElem?_eq_none (by omega)] at ht
    contradiction
  refine ⟨fun _ => ?_, fun _ => ⟨Nat.zero_le _,Nat.le_of_lt hk⟩⟩
  cases b <;> cases z : t.1 <;> rw [z] at h1 <;> first | rfl | omega

theorem singletonRun {w : Word} {i : Nat} (hi : i < w.length)
    (hp : plain w) : run w i i := by
  refine ⟨i,i,w[i].1,(Nat.le_refl _),(Nat.le_refl _),?_⟩
  intro k t ht
  refine ⟨?_,fun h => False.elim (h (hp t (List.mem_of_getElem? ht)))⟩
  intro h
  have : k=i := by omega
  subst k
  rw [List.getElem?_eq_getElem hi] at ht
  exact (congrArg Prod.fst (Option.some.inj ht)).symm

def twig : Nat → Branch
  | 0 => leaf
  | k+1 => node leaf (twig k)

@[simp] theorem twigSize (n : Nat) : leaves (twig n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [twig,leaves,ih]; omega

def bush (n : Nat) := node (node leaf leaf) (node leaf (twig n))
@[simp] theorem bushSize (n : Nat) : leaves (bush n) = n+4 := by
  simp [bush,leaves]; omega
theorem fork (n : Nat) : ¬strip (bush n) := by simp [bush,strip]

theorem opposed {w : Word} {s t : Turn} (h : s.1 ≠ t.1)
    (h0 : w[0]? = some s) (h1 : w[1]? = some t)
    (o : w.length % 2 ≠ 0) : ¬feasible w 0 1 := by
  rintro (⟨l,u,b,hl,hu,inside⟩|⟨_,h2⟩)
  · have a := (inside 0 s h0).1 (by omega)
    have c := (inside 1 t h1).1 (by omega)
    exact h (a.trans c.symm)
  · exact o h2

theorem badFork (side : Bool) (p q : Nat) :
    ¬feasible [(side,bush p),(!side,twig q)] 1 1 := by
  rintro (⟨l,u,b,hl,hu,inside⟩|⟨h,_⟩)
  · have a := inside 0 (side,bush p) rfl
    have c := (inside 1 (!side,twig q) rfl).1 ⟨hl,hu⟩
    have h := (a.1 (a.2 (fork p))).trans c.symm
    cases side <;> contradiction
  · exact fork p (h _ (List.mem_cons_self ..))

theorem singleProjection (a b : Nat) :
    universal false a b ↔ a = 0 ∨ b = 0 ∨ (a ≤ 3 ∧ b ≤ 3) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have ha : a ≥ 1 := by omega
    have hb : b ≥ 1 := by omega
    by_cases big : a ≥ 4
    · apply badFork false (a-4) (b-1)
      exact h _ (by simp [size]; omega) (by simp [size]; omega) 1 1 (Nat.le_refl _)
        (by decide) (by simp)
    · apply badFork true (b-4) (a-1)
      exact h _ (by simp [size]; omega) (by simp [size]; omega) 1 1 (Nat.le_refl _)
        (by decide) (by simp)
  · intro h w ha hb i j hij hj hi
    rcases h with x | x | ⟨x,y⟩
    · exact Or.inl (uniform w false (ha.trans x) i j hi)
    · exact Or.inl (uniform w true (hb.trans x) i j hi)
    · have e : i=j := by simp at hj; omega
      subst i
      exact Or.inl (singletonRun hi (allStrip w (by omega) (by omega)))

theorem withAlignment (a b : Nat) :
    universal true a b ↔ a = 0 ∨ b = 0 ∨ a+b ≤ 2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have ha : a ≥ 1 := by omega
    have hb : b ≥ 1 := by omega
    by_cases big : a ≥ 2
    · let w : Word := [(false,leaf),(true,twig (b-1)),(false,twig (a-2))]
      have hw := h w (by simp [w,size,leaves]; omega) (by simp [w,size]; omega)
        0 1 (by decide) (by decide) (by simp [w])
      exact opposed (s:=(false,leaf)) (t:=(true,twig (b-1))) (by simp)
        rfl rfl (by simp [w]) hw
    · let w : Word := [(true,leaf),(false,twig (a-1)),(true,twig (b-2))]
      have hw := h w (by simp [w,size]; omega) (by simp [w,size,leaves]; omega)
        0 1 (by decide) (by decide) (by simp [w])
      exact opposed (s:=(true,leaf)) (t:=(false,twig (a-1))) (by simp)
        rfl rfl (by simp [w]) hw
  · intro h w ha hb i j hij hj hi
    rcases h with x | x | x
    · exact Or.inl (uniform w false (ha.trans x) i j hi)
    · exact Or.inl (uniform w true (hb.trans x) i j hi)
    · have plainW := allStrip w (by omega) (by omega)
      by_cases e : i=j
      · subst i
        exact Or.inl (singletonRun hi plainW)
      · have n := both w
        exact Or.inr ⟨plainW,by omega⟩

#print axioms singleProjection
#print axioms withAlignment
end StarSpine
