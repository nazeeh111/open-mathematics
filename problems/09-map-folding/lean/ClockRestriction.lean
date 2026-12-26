import DiskClock
import DiskRegion

namespace Morgan.Disk
variable {o : Outline} {W A B : List Cut} {c d e : Cut} {t : Int}

def Here (o : Outline) (W A : List Cut) (t : Int) (x : Nat) :=
  clock o W (x+1) = t + bill W (fun a => if a ∈ A then displacement o (x+1) a else 0)

def Timed (o : Outline) (W A : List Cut) (t : Int) (c : Cut) :=
  ∀ x, c.a ≤ x → x < c.b → Here o W A t x

theorem incoming (sub : W ⊆ A) : Timed o W A 0 c := by
  intro x _ _
  unfold Here clock
  rw [Int.zero_add]
  exact bill_congr (fun a h => (if_pos (sub h)).symm)

theorem peel (ht : Timed o W (c::A) t c) (fresh : c ∉ A) :
    Timed o W A (t + tick o W c) c := by
  intro x l r
  unfold Here
  rw [ht x l r,Int.add_assoc]
  apply congrArg (t + ·)
  unfold tick
  rw [← bill_add]
  apply bill_congr
  intro a _
  by_cases ac : a = c
  · subst a
    simp [fresh,displacement,show c.a < x+1 by omega,show x+1 ≤ c.b by omega]
  simp [ac]

theorem on_left (h : Timed o W (A++B) t c) (j : Branch c d e) (b : Region o e B) :
    Timed o W A t d := by
  intro x l r
  unfold Here
  rw [h x (Nat.le_trans j.fitL.1 l) (Nat.lt_of_lt_of_le r j.fitL.2)]
  apply congrArg (t + ·)
  apply bill_congr
  intro a _
  by_cases m : a ∈ B
  · have le := (b.span a m).1
    have := j.mid
    have ne : ¬a.a < x+1 := by omega
    simp [displacement,ne]
  simp [m]

theorem on_right (h : Timed o W (A++B) t c) (j : Branch c d e) (a : Region o d A) :
    Timed o W B t e := by
  intro x l r
  unfold Here
  rw [h x (Nat.le_trans j.fitR.1 l) (Nat.lt_of_lt_of_le r j.fitR.2)]
  apply congrArg (t + ·)
  apply bill_congr
  intro b _
  by_cases m : b ∈ A
  · have le := (a.span b m).2
    have := j.mid
    have ne : ¬x+1 ≤ b.b := by omega
    simp [displacement,ne]
  simp [m]

theorem local_time (h : Timed o W A t c) {x : Nat} (l : c.a ≤ x) (r : x < c.b)
    (outside : ∀ a ∈ A, x < a.a ∨ a.b ≤ x) : clock o W (x+1) = t := by
  unfold Timed Here at h
  rw [h _ l r]
  have eq : bill W (fun a => if a ∈ A then displacement o (x+1) a else 0) = 0 := by
    apply bill_zero
    intro a _
    by_cases m : a ∈ A
    · have := outside a m
      rw [if_pos m]
      exact if_neg (by omega)
    exact if_neg m
  rw [eq,Int.add_zero]

theorem inner_time (h : Timed o W A t c) (i : fits c.a c.b d) : Timed o W A t d :=
  fun x l r => h x (Nat.le_trans i.1 l) (Nat.lt_of_lt_of_le r i.2)

theorem drop_root (h : Region o d A) (p : d.a > c.a ∨ d.b < c.b) : c ∉ A := by
  intro m
  have := h.span c m
  unfold fits at this
  omega

theorem gap_time (h : Timed o W (A++B) t c) (a : Region o d A) (b : Region o e B)
    {x : Nat} (l : c.a ≤ x) (r : x < c.b)
    (u : x < d.a ∨ d.b ≤ x) (v : x < e.a ∨ e.b ≤ x) : clock o W (x+1) = t := by
  apply local_time h l r
  intro f mf
  rcases List.mem_append.mp mf with k | k
  · have := a.span _ k; unfold fits at this; omega
  · have := b.span _ k; unfold fits at this; omega

end Morgan.Disk
