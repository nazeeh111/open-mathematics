import Direct.AddressPins

/-!
# Writing and counting all copies in the output tree
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

inductive Tree (I : Type)
  | leaf (answer : Bool)
  | node (i : I) (lo hi : Tree I)

def Tree.eval : Tree I → Finset I → Prop
| .leaf a, _ => a = true
| .node i l h, X => if i ∈ X then h.eval X else l.eval X

def Tree.depth : Tree I → ℕ
| .leaf _ => 0
| .node _ l h => max l.depth h.depth + 1

def Tree.leaves : Tree I → ℕ
| .leaf _ => 1
| .node _ l h => l.leaves + h.leaves

/-- Each occurrence has its own children. A path cannot repeat a position. -/
def Tree.fresh : Tree I → Finset I → Prop
| .leaf _, _ => True
| .node i l h, S => i ∈ S ∧ l.fresh (S.erase i) ∧ h.fresh (S.erase i)

structure Valid (f : Finset I → Prop) (U : Finset I) (m : ℕ) (t : Tree I) : Prop where
  exact_on : ∀ X, t.eval X ↔ f X
  small : t.depth ≤ m
  fresh : t.fresh U

theorem leaf_bound (T : Tree I) {m : ℕ} (h : T.depth ≤ m) :
    T.leaves ≤ 2^m := by
  induction T generalizing m with
  | leaf a => simp [Tree.leaves,Nat.one_le_two_pow]
  | node i l r hl hr =>
    cases m with
    | zero => simp [Tree.depth] at h
    | succ m =>
      have u : max l.depth r.depth ≤ m := Nat.le_of_succ_le_succ h
      rw [Tree.leaves,pow_succ,Nat.mul_two]
      exact Nat.add_le_add (hl ((max_le_iff.mp u).1)) (hr ((max_le_iff.mp u).2))

def expand : (Finset I → Prop) → List I → Tree I
| f, [] => .leaf (decide (f ∅))
| f, i :: tail => .node i (expand f tail) (expand (fun X => f (insert i X)) tail)

theorem expand_eval (L : List I) (f : Finset I → Prop) (X : Finset I) :
    (expand f L).eval X ↔ f (X ∩ L.toFinset) := by
  induction L generalizing f with
  | nil => simp [expand,Tree.eval]
  | cons i L ih =>
    rw [expand,Tree.eval]
    split
    · rename_i h
      rw [ih]
      have e : X ∩ (i :: L).toFinset = insert i (X ∩ L.toFinset) := by
        ext z
        by_cases b : z = i
        · simp [b,h]
        · simp [b]
      rw [e]
    · rename_i n
      rw [ih]
      have e : X ∩ (i :: L).toFinset = X ∩ L.toFinset := by
        ext z
        by_cases b : z = i
        · simp [b,n]
        · simp [b]
      rw [e]

theorem expand_depth (f : Finset I → Prop) (L : List I) :
    (expand f L).depth = L.length := by
  induction L generalizing f with
  | nil => rfl
  | cons i L ih => simp [expand,Tree.depth,ih]

theorem expand_fresh (f : Finset I → Prop) (L : List I)
    (no : L.Nodup) (scope : L.toFinset ⊆ U) : (expand f L).fresh U := by
  induction L generalizing f U with
  | nil => exact True.intro
  | cons i L ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp no
    have sub : L.toFinset ⊆ U.erase i := by
      intro z az
      have inL := List.mem_toFinset.mp az
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, scope (by simp [inL])⟩
    rw [expand,Tree.fresh]
    exact ⟨scope (by simp),ih _ nd sub,ih _ nd sub⟩

theorem expand_ok {m : ℕ} (fit : Supports f X) (sub : X ⊆ U) (bound : X.card ≤ m) :
    Valid f U m (expand f X.toList) := by
  constructor
  · intro Y
    rw [expand_eval,Finset.toList_toFinset]
    exact (fit Y).symm
  · simpa [expand_depth] using bound
  · exact expand_fresh _ _ (nodup_toList _) (by simpa)

theorem join {m : ℕ} {l r : Tree I} (sub : i ∈ U)
    (a : Valid (restrict f i false) (U.erase i) m l)
    (b : Valid (restrict f i true) (U.erase i) m r) :
    Valid f U (m+1) (.node i l r) := by
  refine ⟨fun X => ?_,Nat.succ_le_succ (max_le a.small b.small),sub,a.fresh,b.fresh⟩
  have e := restrict_value f i X
  rw [Tree.eval]
  split
  · rename_i h
    rw [b.exact_on]
    simpa [h] using e
  · rename_i h
    rw [a.exact_on]
    simpa [h] using e

end Direct.Address
