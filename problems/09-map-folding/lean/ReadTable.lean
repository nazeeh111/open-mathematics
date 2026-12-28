import PackedRules
import SplitRules

namespace Morgan.Packed
open Sweep Disk

def decode (n t : Nat) : Int := (t : Int) - width n

@[simp] theorem center (n : Nat) : decode n (width n) = 0 := by simp [decode]

def tops (p : Nat) (i j : Nat) := br p i (j-1)
def bots (p : Nat) (i j : Nat) := br p (j-1) i
def centerAt (n i s : Nat) := br (same i 1) (width n) s

structure Test (o : Outline) (n k : Nat) (atom : Nat → Nat) (C : Nat → Prop) : Prop where
  turn : Turns o
  pos : o.pos 0 = true
  length : o.size = width n
  read : ∀ x, x < width n → atom x = o.atom x
  sub : ∀ {i j t}, i ≤ width n → j ≤ width n → t < base n →
    C (addr n k i j t) → Accept o i j (decode n t)

variable {o : Outline} {n k p i j s z t : Nat} {atom dir C : Nat → Nat}
  {uses : Nat → Prop}

theorem Test.lo (u : Test o n k atom uses) (h : Span o i j) : i < width n :=
  Nat.lt_of_lt_of_le h.lt (Nat.le_trans h.mx (Nat.le_of_eq u.length))

theorem Test.hi (u : Test o n k atom uses) (h : Span o i j) : j ≤ width n :=
  Nat.le_trans h.mx (Nat.le_of_eq u.length)

theorem Test.zero (u : Test o n k atom uses) (i0 : i ≤ width n) (j0 : j ≤ width n)
    (e : uses (addr n k i j (width n))) : Accept o i j 0 := by
  simpa only [center] using u.sub i0 j0 (by unfold base; omega) e

theorem zero_iff (e : centerAt n i s = width n) : i = 1 ∨ decode n s = 0 := by
  by_cases l : i = 1
  · exact .inl l
  simp [centerAt,br,same,l] at e
  simp [e]

theorem dichotomy {v : Nat} {A B : Row} (h : Rows uses (select v A B)) :
    Rows uses A ∨ Rows uses B := by
  by_cases e : v = 0
  · exact .inr (by simpa [select,br,e] using h)
  exact .inl (by simpa [select,br,e] using h)

theorem active_decoded (e : active n k i j dir = 1)
    (li : i ≤ width n) (lj : j ≤ width n) (size : o.size = width n)
    (d : ∀ x, x ≤ width n → dir x = (o.pos x).toNat) : Span o i j := by
  simp only [active,times,less_iff,d i li,d j lj] at e
  obtain ⟨⟨⟨_,lt⟩,_⟩,ne⟩ := e
  refine ⟨lt,by omega,?_⟩
  intro eq
  simp [eq,same] at ne

theorem read_leaf (u : Test o n k atom uses) (h : Span o i j)
    (r : Rows uses (leaf n i j (centerAt n i s) (atom i))) :
    Accept o i j (decode n s) := by
  simp only [leaf,row_blank,times,same_iff,u.read i (u.lo h)] at r
  obtain ⟨⟨rfl,t⟩,e⟩ := r
  exact bud_rule u.turn h t (zero_iff e)

private theorem offset (v : Nat) (c : Nat) (h : v < 2) (p : 0 < c+2*v) :
    decode n (c+2*v-1) = decode n c - sign v := by
  unfold decode sign
  split <;> omega

theorem read_skip (u : Test o n k atom uses) (h : Span o i j)
    (r : Rows uses (skip n k i j s (o.pos i).toNat
      (atom (bots (o.pos i).toNat i j)))) : Accept o i j (decode n s) := by
  have l := u.lo h
  have b := u.hi h
  have lt := h.lt
  cases e : o.pos i
  · have n0 : i ≠ 0 := by
      intro z
      rw [z,u.pos] at e
      contradiction
    simp only [e,Bool.toNat_false,skip,bots,br,same,n0,if_false,if_true,
      u.read i l,row_single,times,less_iff,Nat.sub_zero] at r
    obtain ⟨⟨x,p,small⟩,c⟩ := r
    have a := u.sub (i := i+1) (j := j) l b small c
    rw [offset _ _ x p] at a
    exact skip_neg u.turn h e x a
  · cases j with
    | zero => omega
    | succ j =>
      have hj : j < width n := b
      by_cases n0 : i = 0
      · subst i
        simp [e,Bool.toNat_true,skip,bots,br,same,u.read j hj,row_single,times,less_iff] at r
        obtain ⟨⟨x,_⟩,c⟩ := r
        exact skip_pos u.turn h e x (.inl rfl) (u.zero (by omega) (by omega) c)
      simp [e,Bool.toNat_true,skip,bots,br,same,n0,u.read j hj,row_single,times,less_iff] at r
      obtain ⟨⟨x,p,small⟩,c⟩ := r
      exact skip_pos u.turn h e x (.inr (offset _ _ x p)) (u.sub (by omega) (by omega) small c)

theorem read_match (u : Test o n k atom uses) (h : Span o i j)
    (r : Rows uses (matched n k i j (centerAt n i s)
      (atom (tops (o.pos i).toNat i j)) (atom (bots (o.pos i).toNat i j)))) :
    Accept o i j (decode n s) := by
  have l := u.lo h
  have b := u.hi h
  have lt := h.lt
  cases j with
  | zero => omega
  | succ j =>
    have hj : j < width n := b
    simp only [matched,row_single,times,same_iff,less_iff,Nat.succ_sub_one] at r
    obtain ⟨⟨⟨n,e⟩,z⟩,c⟩ := r
    have a := u.zero l (Nat.le_of_lt hj) c
    cases x : o.pos i <;>
      simp [x,tops,bots,br,u.read j hj,u.read i l] at n e
    · exact match_rule u.turn h n e (zero_iff z) a
    exact match_rule u.turn h (e.symm ▸ n) e.symm (zero_iff z) a

theorem read_free (u : Test o n k atom uses) (h : Span o i j)
    (r : Rows uses (infinity n k i j (o.pos i).toNat
      (atom (tops (o.pos i).toNat i j)))) : Accept o i j (decode n s) := by
  simp only [infinity,row_single,times,same_iff,less_iff] at r
  obtain ⟨⟨rfl,e⟩,c⟩ := r
  have b := u.hi h
  have lt := h.lt
  cases j with
  | zero => omega
  | succ j =>
    have hj : j < width n := b
    simp [u.turn.neg,tops,br,u.read j hj] at e c
    exact free_rule u.turn h e (u.zero (by omega) (by omega) c)

end Morgan.Packed
