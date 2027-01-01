import WallWords

/-! Reduction of phase projections with reversible deletion records.
The list representation of the stack puts the most recent letter first.
Ranks in the records count from the beginning of the unreversed word. -/

namespace PalletLoading.Marked
open List

abbrev Word := List ℕ
abbrev History := List (ℕ × ℕ)

def Valid (w : ℕ) (u : Word) : Prop := ∀ x ∈ u, x < w

/-- Advance the stack one input letter. A record stores the rank *after*
deleting the run, and the phase of the deleted letters. -/
def push (w x : ℕ) (s : Word × History) : Word × History :=
  if s.1.take (w-1) = replicate (w-1) x then
    let z := s.1.drop (w-1)
    (z,(z.length,x)::s.2)
  else (x::s.1,s.2)

def stack (w : ℕ) : Word → Word × History
  | [] => ([],[])
  | x::u => push w x (stack w u)

def pack (w : ℕ) (u : Word) : Word × History :=
  let s := stack w u.reverse
  (s.1.reverse,s.2)

def normal (w : ℕ) (u : Word) : Word := (pack w u).1

/-- Restore from the ranks and letters alone. The rank is checked at the
time of its insertion and can be zero or the entire current length. -/
def restore (w : ℕ) (s : Word) : History → Option Word
  | [] => some s
  | (r,x)::t =>
    if r ≤ s.length ∧ x < w then
      restore w (s.take r ++ replicate w x ++ s.drop r) t
    else none

variable {w k x r h : ℕ} {u v z : Word} {t : History}

theorem beside (e : PhaseEquivalent w u v) (p s : Word) :
    PhaseEquivalent w (p ++ u ++ s) (p ++ v ++ s) := by
  induction e with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | erase a b y =>
    simpa only [append_assoc] using PhaseEquivalent.erase (period:=w) (p++a) (b++s) y

theorem reverse_eq (e : PhaseEquivalent w u v) :
    PhaseEquivalent w u.reverse v.reverse := by
  induction e with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | erase a b y =>
    simpa only [reverse_append,reverse_replicate,append_assoc] using
      PhaseEquivalent.erase (period:=w) b.reverse a.reverse y

theorem append_eq (e : PhaseEquivalent w u v) (f : PhaseEquivalent w z s) :
    PhaseEquivalent w (u++z) (v++s) := by
  have a := beside e [] z
  have b := beside f v []
  simp only [nil_append,append_nil] at a b
  exact a.trans b

private theorem take_start (w x : ℕ) (s : Word) :
    s.take w = replicate w x ↔ Words.starts w x s := by
  constructor
  · intro eq
    exact ⟨s.drop w,by rw [← eq,take_append_drop]⟩
  · rintro ⟨t,rfl⟩
    simp

private theorem stack_spec (k : ℕ) (v : Word) :
    (stack (k+1) v).1 = Words.readWord k v := by
  induction v with
  | nil => rfl
  | cons y s ih =>
    rw [stack,Words.readWord,Words.push,push]
    simp only [Nat.add_sub_cancel,ih]
    split
    next yes => simp [ih,(take_start _ _ _).mp yes]
    next no => simp [ih,mt (take_start _ _ _).mpr no]

theorem normal_eq (pos : 0 < w) (e : PhaseEquivalent w u v) :
    normal w u = normal w v := by
  cases w with
  | zero => omega
  | succ k =>
    simp only [normal,pack,stack_spec,Words.invariant (reverse_eq e)]

private theorem restore_stack (pos : 0 < w) (valid : Valid w u) (s : Word) :
    restore w ((stack w u).1.reverse ++ s) (stack w u).2 = some (u.reverse ++ s) := by
  induction u generalizing s with
  | nil => rfl
  | cons y u ih =>
    obtain ⟨hy,hu⟩ : y < w ∧ Valid w u := by simpa [Valid] using valid
    specialize ih hu (y::s)
    generalize hs : stack w u = p at ih
    rcases p with ⟨z,t⟩
    rw [stack,hs,push]
    simp only [reverse_cons,append_assoc,singleton_append] at ih ⊢
    split
    next eq =>
      obtain ⟨b,hb⟩ := (take_start _ _ _).mp eq
      rw [hb] at ih ⊢
      have ed : (replicate (w-1) y ++ b).drop (w-1) = b := by
        simp
      simp only [ed,reverse_append,reverse_replicate,append_assoc] at ih ⊢
      rw [restore,if_pos (by simp [hy])]
      have len : b.length = b.reverse.length := (length_reverse (as:=b)).symm
      rw [len,take_left,drop_left]
      have ex : replicate w y = replicate (w-1) y ++ [y] := by
        rw [← replicate_succ', Nat.sub_add_cancel pos]
      simpa only [ex,append_assoc,singleton_append] using ih
    next no =>
      simpa only [reverse_cons,append_assoc,singleton_append] using ih

theorem recovery (pos : 0 < w) (valid : Valid w u) :
    restore w (normal w u) (pack w u).2 = some u := by
  have v : Valid w u.reverse := by simpa [Valid] using valid
  simpa [normal,pack] using restore_stack pos v []

theorem restore_sound (ok : restore w u t = some v) :
    PhaseEquivalent w u v ∧ v.length = u.length + w*t.length := by
  induction t generalizing u with
  | nil =>
    simp only [restore,Option.some.injEq] at ok
    exact ⟨ok ▸ .refl _,by simp [ok]⟩
  | cons p t ih =>
    rcases p with ⟨n,x⟩
    rw [restore] at ok
    split at ok
    next =>
      obtain ⟨e,sz⟩ := ih ok
      have eq := (PhaseEquivalent.erase (period:=w) (u.take n) (u.drop n) x).symm.trans e
      rw [take_append_drop] at eq
      have len := congrArg List.length (take_append_drop n u)
      rw [length_append] at len
      refine ⟨eq,?_⟩
      simp only [length_cons,Nat.mul_succ,length_append,length_replicate] at sz ⊢
      omega
    next => contradiction

theorem normal_equiv (pos : 0 < w) (valid : Valid w u) :
    PhaseEquivalent w (normal w u) u :=
  (restore_sound (recovery pos valid)).1

theorem normal_length (pos : 0 < w) (valid : Valid w u) :
    u.length = (normal w u).length + w*(pack w u).2.length :=
  (restore_sound (recovery pos valid)).2

theorem bounded (pw : 0 < w) (ph : 0 < h) (vu : Valid w u) (vz : Valid h z)
    {L : ℕ} (fit : h*u.length + w*z.length ≤ L) :
    (pack w u).2.length + (pack h z).2.length ≤ L/(h*w) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos ph pw)).2
  have hu : w*(pack w u).2.length ≤ u.length := by
    have := normal_length pw vu
    omega
  have hz : h*(pack h z).2.length ≤ z.length := by
    have := normal_length ph vz
    omega
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm h w, Nat.mul_assoc]
  exact (Nat.add_le_add (Nat.mul_le_mul_left h hu) (Nat.mul_le_mul_left w hz)).trans fit

theorem no_restoration (pw : 0 < w) (vu : Valid w u) (short : u.length < w) :
    normal w u = u ∧ (pack w u).2 = [] := by
  have sz := normal_length pw vu
  have emp : (pack w u).2 = [] := by
    by_contra bad
    have ge : w ≤ w * (pack w u).2.length := Nat.le_mul_of_pos_right w (by
      have := length_pos_iff.mpr bad
      omega)
    omega
  have ok := recovery pw vu
  rw [emp,restore] at ok
  exact ⟨Option.some.inj ok,emp⟩

end PalletLoading.Marked
