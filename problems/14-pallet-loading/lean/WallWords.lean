import PhaseWords
import Mathlib.Data.List.Basic

/-! A wall word and a sequence of replacements of constant blocks.
The exponent is k+1. The proof uses finite lists only. -/
namespace PalletLoading.Words

variable {α : Type} {k : ℕ}

def starts (k : ℕ) (x : α) (w : List α) : Prop :=
  ∃ s, w = List.replicate k x ++ s

def clear (k : ℕ) (w : List α) : Prop :=
  ∀ p x s, w ≠ p ++ List.replicate (k+1) x ++ s

noncomputable section
open scoped Classical

def push (k : ℕ) (x : α) (w : List α) : List α :=
  if starts k x w then w.drop k else x::w

def readWord (k : ℕ) : List α → List α
  | [] => []
  | x::w => push k x (readWord k w)

private theorem prefix_clear {u v : List α} (h : clear k (u++v)) : clear k v := by
  intro p x s e
  apply h (u++p) x s
  simp only [e,List.append_assoc]

private theorem push_clear (x : α) {w : List α} (h : clear k w) :
    clear k (push k x w) := by
  unfold push
  split
  next yes =>
    obtain ⟨s,rfl⟩ := yes
    rw [show (List.replicate k x ++ s).drop k = s by simp]
    exact prefix_clear h
  next no =>
    rintro (_|⟨a,p⟩) y s e
    · simp only [List.nil_append,List.replicate_succ,List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      exact no ⟨s,e⟩
    · simp only [List.cons_append,List.cons.injEq] at e
      exact h p y s e.2

private theorem reduced (w : List α) : clear k (readWord k w) := by
  induction w with
  | nil =>
    intro p x s e
    have n := congrArg List.length e
    simp [readWord] at n
    omega
  | cons x w ih => exact push_clear x ih

private theorem front (x : α) (w : List α) :
    ∃ r s, w = List.replicate r x ++ s ∧ ¬starts 1 x s := by
  induction w with
  | nil => exact ⟨0, [], rfl, by simp [starts]⟩
  | cons y w ih =>
    by_cases eq : y=x
    · obtain ⟨r,s,e,h⟩ := ih
      exact ⟨r+1,s,by simp [eq,e,List.replicate_succ],h⟩
    · exact ⟨0,y::w,rfl,by simp [starts,eq]⟩

private theorem shorter (x : α) (n m : ℕ) (s : List α)
    (hs : ¬starts 1 x s) (lt : m<n) :
    ¬starts n x (List.replicate m x ++ s) := by
  rintro ⟨u,e⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
  rw [show n=m+(j+1) by omega, List.replicate_add, List.append_assoc] at e
  have d := List.append_cancel_left e
  exact hs ⟨List.replicate j x ++ u,by simpa [List.replicate_succ] using d⟩

private theorem add_block (x : α) (n r : ℕ) (s : List α)
    (hs : ¬starts 1 x s) (lim : n+r ≤ k) (v : List α)
    (hv : readWord k v = List.replicate r x ++ s) :
    readWord k (List.replicate n x ++ v) = List.replicate (n+r) x ++ s := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, readWord, ih (by omega)]
    rw [push, if_neg (shorter x k (n+r) s hs (by omega))]
    simp [Nat.succ_add,List.replicate_succ]

private theorem power (x : α) (w : List α) :
    readWord k (List.replicate (k+1) x ++ w) = readWord k w := by
  obtain ⟨r,s,e,hs⟩ := front x (readWord k w)
  have le : r ≤ k := by
    by_contra! gt
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ r by omega)
    apply reduced w [] x (List.replicate j x ++ s)
    rw [e,hj,List.replicate_add,List.nil_append,List.append_assoc]
  let u := List.replicate (k-r+1) x ++ w
  have eq : readWord k u = List.replicate 0 x ++ s := by
    unfold u
    rw [List.replicate_succ,List.cons_append,readWord,
        add_block x (k-r) r s hs (by omega) w e, Nat.sub_add_cancel le,
        push, if_pos (show starts k x (List.replicate k x ++ s) from ⟨s,rfl⟩)]
    simp
  have atEnd := add_block x r 0 s hs (by omega) u eq
  rw [Nat.add_zero,← e] at atEnd
  unfold u at atEnd
  rw [← List.append_assoc, ← List.replicate_add,show r+(k-r+1)=k+1 by omega] at atEnd
  exact atEnd

private theorem extend (p : List α) {u v : List α}
    (h : readWord k u = readWord k v) : readWord k (p++u) = readWord k (p++v) := by
  induction p with
  | nil => exact h
  | cons x p ih => rw [List.cons_append, List.cons_append,readWord,readWord,ih]

theorem invariant {u v : List α} (h : PhaseEquivalent (k+1) u v) :
    readWord k u = readWord k v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | erase p s x =>
    rw [List.append_assoc]
    exact extend p (power x s)

variable [DecidableEq α]

def changes (p : α) : List α → ℕ
  | [] => 0
  | x::w => (if p=x then 0 else 1) + changes x w

private theorem same (x : α) (n : ℕ) (s : List α) :
    changes x (List.replicate n x ++ s) = changes x s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, changes, ih]

private theorem base (x p : α) (s : List α) : changes x s ≤ changes p s + 1 := by
  cases s with
  | nil => simp [changes]
  | cons y s => simp only [changes]; split <;> split <;> omega

private theorem cost (k : ℕ) (w : List α) :
    ∃ d : ℕ, w.length = (readWord k w).length + (k+1)*d ∧
      ∀ p, changes p w ≤ changes p (readWord k w) + 2*d := by
  induction w with
  | nil => exact ⟨0,by simp [readWord],by simp [readWord, changes]⟩
  | cons x w ih =>
    obtain ⟨d,l,r⟩ := ih
    rw [readWord,push]
    split
    next yes =>
      obtain ⟨s,hs⟩ := yes
      rw [hs] at l r ⊢
      simp only [List.length_append,List.length_replicate] at l
      rw [show (List.replicate k x ++ s).drop k = s by simp]
      refine ⟨d+1,by rw [List.length_cons,Nat.mul_add,Nat.mul_one]; omega,?_⟩
      intro p
      have bound := r x
      rw [same] at bound
      have := base x p s
      rw [changes]
      split <;> omega
    next no =>
      refine ⟨d,by simp only [List.length_cons]; omega,?_⟩
      intro p
      rw [changes,changes]
      have := r x
      omega

omit [DecidableEq α] in
private theorem monoWall (k n : ℕ) (x : α) :
    ∃ j : ℕ, readWord k (List.replicate n x) = List.replicate j x := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨j,e⟩ := ih
    rw [List.replicate_succ,readWord,e,push]
    split
    · exact ⟨j-k,by simp⟩
    · exact ⟨j+1,by simp [List.replicate_succ]⟩

/-- The number of changes is at most twice the number of complete blocks when the
initial letter is the wall phase. No bound on the number of swaps is needed. -/
theorem wall_bound {w : List α} {x : α} {n S : ℕ}
    (h : PhaseEquivalent (k+1) (List.replicate n x) w) (lim : w.length ≤ (k+1)*S) :
    changes x w ≤ 2*S := by
  obtain ⟨d,l,r⟩ := cost k w
  have hd : d ≤ S := by
    exact Nat.le_of_mul_le_mul_left (by omega : (k+1)*d ≤ (k+1)*S) (by omega)
  obtain ⟨j,eq⟩ := monoWall k n x
  have b := r x
  rw [← invariant h,eq] at b
  have e := same x j []
  rw [List.append_nil,changes] at e
  omega

end

/-- At a fixed residue in a full column no two different projected
horizontal boundaries with indices less than b can occur. -/
theorem unique_boundary {a b i j u v : ℕ} (h : b.Coprime a)
    (hi : i < b) (hj : j < b)
    (same : (a*i+b*u) % b = (a*j+b*v) % b) : i = j := by
  have e : (a*i)%b = (a*j)%b := by simpa [Nat.add_mod] using same
  have m : a*i+b*(a*j/b) = a*j+b*(a*i/b) := by
    have ha := Nat.mod_add_div (a*i) b
    have hb := Nat.mod_add_div (a*j) b
    omega
  have f := countsCongruentOfSameHeight h m
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at f

end PalletLoading.Words

#print axioms PalletLoading.Words.unique_boundary

#print axioms PalletLoading.Words.invariant
#print axioms PalletLoading.Words.wall_bound
