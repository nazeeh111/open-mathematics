import RankTrack

/-! Only earlier hinges on the same page that straddle a wall pair
can contribute to its signed height. -/
namespace Morgan.Bank
open Comb Sweep DiskWords

def Board.jump (b : Board) (i j : Nat) := b.probe i j - b.probe i (j+1)

def Board.crossings (b : Board) (i j : Nat) :=
  if j%2 = i%2 then b.side j * b.jump i j else 0

variable {v : Strip} {i j k : Nat} {b : Board}

theorem Board.Legal.jump_eq (e : b.Legal) (hi : i+1 < b.s.n) (hj : j+1 < i)
    (h : j%2=i%2) : b.jump i j = b.jump (i+1) j := by
  have := e.across i j hj hi h
  unfold Board.jump; omega

theorem Board.Legal.sum (e : b.Legal) (a : b.exterior) (hi : i<b.s.n) :
    b.load i = total (b.crossings i) i := by
  suffices ∀ n, n ≤ i → n%2=i%2 → total (b.charges i) n = total (b.crossings i) n from
    this i (Nat.le_refl _) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l p
    match n with
    | 0 => rfl
    | 1 =>
      simp [total,charges,a _ (by omega) hi,crossings,show 0%2 ≠ i%2 by omega]
    | k+2 =>
      have h := ih k (by omega) (by omega) (by omega)
      rw [total_step,total_step,total_step,total_step,h,Int.add_assoc,Int.add_assoc]
      apply congrArg (_ + ·)
      have hk' : k%2=i%2 := by omega
      have t : (k+1)%2 ≠ i%2 := by omega
      simp only [crossings,hk',if_true,if_neg t,charges,jump,e.reverse k (by omega),Int.mul_sub,
        Int.mul_add,Int.mul_neg,Int.neg_mul,Int.add_zero,Int.sub_eq_add_neg]

def Board.calm (b : Board) := ∀ i, i+1 < b.s.n → b.step i < 2 → b.load i = 0

theorem Board.Legal.quiet_of (e : b.Legal) (r : b.exterior)
    (h : ∀ i j, i+1 < b.s.n → j+1 < i → i%2 = j%2 → b.step i < 2 → b.jump i j = 0) :
    b.calm := by
  intro i hi s
  rw [e.sum r (by omega)]
  have g : ∀ j, j<i → b.crossings i j=0 := by
    intro j l
    unfold crossings
    split
    next p => simp [h i j hi (by omega) p.symm s]
    rfl
  suffices ∀ k, k≤i → total (b.crossings i) k=0 from this _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [total_step,g k (by omega),ih (by omega),Int.add_zero]

theorem quiet_high (h : b.calm) (l : i+k < b.s.n) (a : Pulse) (u : a ∈ b.events i k) :
    (a.h=0 ∨ a.h=1) ∧ a.mark<2 := by
  induction k generalizing i with
  | zero => simp [Board.events] at u
  | succ k ih =>
    rw [Board.events] at u
    by_cases g : b.step i < 2
    · rw [if_pos g,List.mem_cons] at u
      rcases u with rfl | u
      · refine ⟨?_,g⟩
        simp only [Board.ordinate,h i (by omega) g,Int.mul_zero,Int.add_zero,Board.terminal]
        split <;> simp
      exact ih (i:=i+1) (by omega) u
    rw [if_neg g] at u
    exact ih (i:=i+1) (by omega) u

theorem self_weave {s : List Pulse} (h : ∀ a ∈ s, High a) : Weave s s := by
  induction s with
  | nil => exact .nil
  | cons a s ih => exact Weave.app (.bare (h a (by simp)).2.2) (ih (by simp_all))

theorem Rooted.easy (a : Rooted v) (h : a.board.calm) : Arm (segment v) := by
  have e (p) (t : p ∈ a.board.events 0 (a.board.s.n-1)) :=
    quiet_high h (by change 0+(v.n-1)<v.n; have := a.agree.nonempty; omega) p t
  have g : ∀ p ∈ schedule a.board, High p := by
    intro p u
    rw [schedule,echo,List.mem_append] at u
    unfold High
    rcases u with u|u
    · obtain ⟨x,y⟩ := e p u; omega
    obtain ⟨z,f,rfl⟩ := List.mem_map.mp u
    obtain ⟨x,y⟩ := e z (List.mem_reverse.mp f)
    unfold down; dsimp; omega
  exact a.open_of (self_weave g) g

end Morgan.Bank
