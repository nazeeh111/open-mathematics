import Monotone.Rank

/-! An outer game with nonnegative costs. All auxiliary trees can be unfolded
as ordinary binary trees. No bound on the number of queries per block is assumed. -/
namespace CubeTree
namespace Tree
variable {I : Type}

def weighted (w : I → ℕ) : Tree I → ℕ
| .leaf _ => 0
| .ask i l r => w i + fork (l.weighted w) (r.weighted w)

def pin [DecidableEq I] (i : I) (v : Bool) : Tree I → Tree I
| .leaf y => .leaf y
| .ask j a b =>
  if i = j then if v then b.pin i v else a.pin i v
  else .ask j (a.pin i v) (b.pin i v)

variable [DecidableEq I] (i : I)

theorem eval_pin (t : Tree I) (v : Bool) (x : I → Bool) (h : x i = v) :
    (t.pin i v).eval x = t.eval x := by
  induction t with
  | leaf => rfl
  | ask j a b ha hb =>
    by_cases e : i = j
    · subst j
      cases v <;> simp [pin,eval,h,ha,hb]
    · simp [pin,eval,e,ha,hb]

theorem weight_pin (t : Tree I) (v : Bool) {w z : I → ℕ}
    (eq : ∀ j, i ≠ j → z j = w j) :
    (t.pin i v).weighted z ≤ t.weighted w := by
  induction t with
  | leaf => exact le_rfl
  | ask j a b ha hb =>
    by_cases e : i = j
    · subst j
      obtain ⟨h₀, h₁, _⟩ := fork_bounds (a.weighted w) (b.weighted w)
      cases v <;> simp only [pin, if_true, Bool.false_eq_true, if_false, weighted] <;> omega
    · simp only [pin, if_neg e, weighted, eq j e]
      exact Nat.add_le_add_left (fork_mono ha hb) _

def prune (i : I) : Tree I → Tree I
| .leaf y => .leaf y
| .ask j a b =>
  if i = j then .ask i (a.pin i false) (b.pin i true)
  else .ask j (a.prune i) (b.prune i)

theorem eval_prune (t : Tree I) (x : I → Bool) :
    (t.prune i).eval x = t.eval x := by
  induction t with
  | leaf => rfl
  | ask j a b ha hb =>
    by_cases e : i = j
    · subst j
      cases v : x i
      · simpa [prune,eval,v] using eval_pin i a false x v
      · simpa [prune,eval,v] using eval_pin i b true x v
    · simp [prune,eval,e,ha,hb]

theorem weight_prune (t : Tree I) {w z : I → ℕ} (inc : z i ≤ w i + 1)
    (eq : ∀ j, i ≠ j → z j = w j) :
    (t.prune i).weighted z ≤ t.weighted w + 1 := by
  induction t with
  | leaf => exact Nat.zero_le _
  | ask j a b ha hb =>
    by_cases e : i = j
    · subst j
      simp only [prune,if_true,weighted]
      have hf := fork_mono (weight_pin i a false eq) (weight_pin i b true eq)
      omega
    · simp only [prune,if_neg e,weighted,eq j e]
      have h := fork_mono ha hb
      rw [fork_plus] at h
      omega

end Tree

namespace Product

open Tree
variable {J : Type}
abbrev Word (J : Type) := J → Bool

def Hard (P : Word J → Prop) (g : Word J → Bool) (r : ℕ) :=
  ∀ t : Tree J, (∀ x, P x → t.eval x = g x) → r ≤ t.rank

def Live (P : Word J → Prop) (g : Word J → Bool) :=
  ∀ y, ∃ x, P x ∧ g x = y

def slice (P : Word J → Prop) (j : J) (v : Bool) := fun x => P x ∧ x j = v

lemma hard_live {P : Word J → Prop} {g : Word J → Bool} {r : ℕ}
    (h : Hard P g (r+1)) : Live P g := by
  intro y
  apply Classical.byContradiction
  intro no
  have a : ∀ x, P x → (Tree.leaf (!y) : Tree J).eval x = g x := by
    intro x hx
    have ne : g x ≠ y := fun e => no ⟨x,hx,e⟩
    cases t : g x <;> cases y <;> simp_all [eval]
  have k := h (.leaf (!y)) a
  simp [rank] at k

lemma live_hard {P : Word J → Prop} {g : Word J → Bool} (h : Live P g) :
    Hard P g 1 := by
  rintro (_|⟨j,a,b⟩) exact_t
  · rename_i v
    obtain ⟨x,hx,hh⟩ := h (!v)
    have eq := (exact_t x hx).trans hh
    cases v <;> simp [eval] at eq
  · rw [rank]; obtain ⟨_,_,_⟩ := fork_bounds a.rank b.rank; omega

/-- If neither cofactor preserves the old lower bound on rank, both retain
all but one. Here the raw probe may have been preceded by arbitrary other probes. -/
lemma loss {P : Word J → Prop} {g : Word J → Bool} {r : ℕ} {j : J}
    (h : Hard P g (r+1)) (drop : ∀ v, ¬Hard (slice P j v) g (r+1)) :
    ∀ v, Hard (slice P j v) g r := by
  classical
  have get (v) : ∃ t : Tree J, (∀ x, slice P j v x → t.eval x = g x) ∧ t.rank ≤ r := by
    have h' := drop v
    unfold Hard at h'
    push_neg at h'
    obtain ⟨t,ht,le⟩ := h'
    exact ⟨t,ht,by omega⟩
  obtain ⟨a,ha,ra⟩ := get false
  obtain ⟨b,hb,rb⟩ := get true
  have pair (u v : Tree J)
      (hu : ∀ x, slice P j false x → u.eval x = g x)
      (hv : ∀ x, slice P j true x → v.eval x = g x) :
      r+1 ≤ fork u.rank v.rank := by
    apply h (.ask j u v)
    intro x hx
    cases e : x j
    · simpa [eval,e] using hu x ⟨hx,e⟩
    · simpa [eval,e] using hv x ⟨hx,e⟩
  intro v t ht
  cases v
  · have cost := pair t b ht hb
    unfold fork at cost; split at cost <;> omega
  · have cost := pair a t ha ht
    unfold fork at cost; split at cost <;> omega

end Product
end CubeTree
