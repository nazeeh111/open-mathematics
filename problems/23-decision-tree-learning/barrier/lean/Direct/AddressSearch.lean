import Direct.AddressTree
import Direct.AddressTable

/-!
# Trying two tests and certifying every reported tree
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

variable {q : I → Bool → Option (Tree I)} {L : List I} {m : ℕ} {t : Tree I}

/-- Try the low child first. A discarded trial need not allocate the
second child if the first call has already failed. -/
def attempt (q : I → Bool → Option (Tree I)) (i : I) : Option (Tree I) := do
  let l ← q i false
  let r ← q i true
  return .node i l r

def search (q : I → Bool → Option (Tree I)) : List I → Option (Tree I)
| [] => none
| i :: tail => match attempt q i with
  | none => search q tail
  | some a => some a

theorem attempt_success (e : attempt q i = some t) :
    ∃ l r, q i false = some l ∧ q i true = some r ∧ t = .node i l r := by
  cases lo : q i false <;> cases hi : q i true <;> simp_all [attempt]

theorem search_returns (e : search q L = some t) :
    ∃ i ∈ L, ∃ l r, q i false = some l ∧ q i true = some r ∧ t = .node i l r := by
  induction L with
  | nil => simp [search] at e
  | cons i L ih =>
    rw [search] at e
    cases ai : attempt q i with
    | none =>
      rw [ai] at e
      obtain ⟨j,hj,u⟩ := ih e
      exact ⟨j,List.mem_cons_of_mem _ hj,u⟩
    | some a =>
      rw [ai] at e
      cases e
      exact ⟨i,List.mem_cons_self,attempt_success ai⟩

theorem search_possible (mem : i ∈ L) (ok : ∀ v, ∃ l, q i v = some l) :
    ∃ T, search q L = some T := by
  obtain ⟨l,a⟩ := ok false
  obtain ⟨r,b⟩ := ok true
  have good : attempt q i ≠ none := by simp [attempt,a,b]
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rw [search]
    cases ej : attempt q j with
    | some t => exact ⟨t,rfl⟩
    | none =>
      rcases List.mem_cons.mp mem with h|h
      · subst j; contradiction
      · exact ih h

/-- The only inputs are the two numerical budgets, the target predicate
and the current finite set of positions. No privileged information on
the control decomposition appears in the definition. -/
def learn (w : ℕ) : ℕ → (Finset I → Prop) → Finset I → Option (Tree I)
| 0, f, U => match table f U w ∅ with
  | some S => some (expand f S.toList)
  | none => none
| b+1, f, U => match table f U (b+1+w) ∅ with
  | some S => some (expand f S.toList)
  | none =>
    search (fun i v => learn w b (restrict f i v) (U.erase i)) (options f U).toList

theorem from_table (inc : Monotone f) (used : Supports f U)
    (e : table f U m ∅ = some X) :
    Valid f U m (expand f X.toList) := by
  obtain ⟨sub,k,fit⟩ := table_ok inc used (empty_subset U) e
  exact expand_ok fit sub (by simpa using k)

/-- Every reported tree is exact, even on a monotone input lacking
the hidden decomposition. -/
theorem sound (inc : Monotone f) (used : Supports f U) {b w : ℕ}
    (ret : learn w b f U = some t) : Valid f U (b+w) t := by
  induction b generalizing f U t with
  | zero =>
    rw [learn] at ret
    split at ret
    · rename_i e
      cases ret
      rw [Nat.zero_add]
      exact from_table inc used e
    · contradiction
  | succ b ih =>
    rw [learn] at ret
    split at ret
    · rename_i e
      cases ret
      exact from_table inc used e
    · obtain ⟨i,hi,l,r,lo,up,rfl⟩ := search_returns ret
      have u := options_sub f U (show i ∈ options f U by simpa using hi)
      have lv := ih (inc.comp (pin_mono i false)) (restrict_support used u false) lo
      have rv := ih (inc.comp (pin_mono i true)) (restrict_support used u true) up
      rw [Nat.succ_add]
      exact join u lv rv

end Direct.Address
