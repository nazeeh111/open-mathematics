import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Lattice

/-! Ranks and leaf counts of ordinary Boolean trees. -/
namespace CubeTree

def fork (a b : ℕ) := if a = b then a+1 else max a b

lemma fork_bounds (a b : ℕ) :
    a ≤ fork a b ∧ b ≤ fork a b ∧ (a < fork a b ∨ b < fork a b) := by
  unfold fork; split <;> omega

lemma fork_mono {a b c d : ℕ} (x : a ≤ c) (y : b ≤ d) :
    fork a b ≤ fork c d := by
  unfold fork; split <;> split <;> omega

lemma fork_plus (a b t : ℕ) : fork (a+t) (b+t) = fork a b + t := by
  unfold fork; split <;> split <;> omega

lemma fork_limit {a b c : ℕ} (x : a ≤ c) (y : b ≤ c) (s : a < c ∨ b < c) :
    fork a b ≤ c := by
  unfold fork; split <;> omega

lemma pow_fork (a b : ℕ) : 2 ^ fork a b ≤ 2^a + 2^b := by
  unfold fork
  split
  · rename_i h; rw [h, pow_succ, Nat.mul_two]
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; exact Nat.le_add_left _ _
    · rw [max_eq_left h]; exact Nat.le_add_right _ _

lemma pow_drop (a b : ℕ) : 2 * (2^a + 2^b) ≤ 3 * 2 ^ fork a b := by
  have hh (i j : ℕ) (h : i < j) : 2 * 2^i ≤ 2^j := by
    rw [mul_comm, ←pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  obtain ⟨ha,hb,h⟩ := fork_bounds a b
  have pa := Nat.pow_le_pow_right (n:=2) (by decide) ha
  have pb := Nat.pow_le_pow_right (n:=2) (by decide) hb
  rcases h with h|h
  · have := hh _ _ h; omega
  · have := hh _ _ h; omega

inductive Tree (I : Type) where
| leaf : Bool → Tree I
| ask : I → Tree I → Tree I → Tree I

namespace Tree

variable {I : Type}

def leaves : Tree I → ℕ
| .leaf _ => 1
| .ask _ a b => a.leaves + b.leaves

def rank : Tree I → ℕ
| .leaf _ => 0
| .ask _ a b => fork a.rank b.rank

def eval (x : I → Bool) : Tree I → Bool
| .leaf z => z
| .ask i a b => if x i then b.eval x else a.eval x

def omitBit (i : I) : Tree I → Prop
| .leaf _ => True
| .ask j a b => i ≠ j ∧ a.omitBit i ∧ b.omitBit i

def fresh : Tree I → Prop
| .leaf _ => True
| .ask i a b => a.omitBit i ∧ b.omitBit i ∧ a.fresh ∧ b.fresh

def cap : ℕ → Tree I → Tree I
| 0, _ => .leaf false
| _+1, .leaf z => .leaf z
| d+1, .ask i a b => .ask i (a.cap d) (b.cap d)

/-- At least d actual queries, counting d=0 even for an immediate leaf. -/
def long (x : I → Bool) : ℕ → Tree I → Bool
| 0, _ => true
| _+1, .leaf _ => false
| d+1, .ask i a b => if x i then b.long x d else a.long x d

theorem size_rank (t : Tree I) : 2^t.rank ≤ t.leaves := by
  induction t with
  | leaf => simp [rank,leaves]
  | ask i a b ha hb =>
    exact (pow_fork a.rank b.rank).trans (Nat.add_le_add ha hb)

theorem cap_size (t : Tree I) (d : ℕ) : (t.cap d).leaves ≤ 2^d := by
  induction d generalizing t with
  | zero => simp [cap,leaves]
  | succ d ih =>
    cases t with
    | leaf z => simpa [cap,leaves] using (Nat.one_le_pow (d+1) 2 (by decide))
    | ask i a b =>
      rw [cap, leaves, pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih a) (ih b)

theorem agree_short (t : Tree I) (x : I → Bool) (d : ℕ)
    (h : t.long x d = false) : (t.cap d).eval x = t.eval x := by
  induction d generalizing t with
  | zero => simp [long] at h
  | succ d ih =>
    cases t with
    | leaf z => rfl
    | ask i a b =>
      cases hi : x i <;> simp only [long, cap, eval, hi, Bool.false_eq_true, if_false, if_true] at *
      · exact ih a h
      · exact ih b h

def plug : Tree I → Tree I → Tree I → Tree I
| .leaf z, a, b => if z then b else a
| .ask i s t, a, b => .ask i (s.plug a b) (t.plug a b)

theorem plug_size (t a b : Tree I) :
    (t.plug a b).leaves ≤ t.leaves * max a.leaves b.leaves := by
  induction t with
  | leaf z => cases z <;> simp [plug, leaves]
  | ask _ s t hs ht =>
    rw [plug, leaves, leaves, Nat.add_mul]
    exact Nat.add_le_add hs ht

theorem plug_rank (t a b : Tree I) :
    (t.plug a b).rank ≤ t.rank + max a.rank b.rank := by
  induction t with
  | leaf z => cases z <;> simp [plug,rank]
  | ask _ s t hs ht =>
    rw [plug, rank, rank, ← fork_plus]
    exact fork_mono hs ht

end Tree
end CubeTree
