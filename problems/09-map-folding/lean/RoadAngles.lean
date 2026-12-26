import RoadBalance

/-! Endpoints visible from the exterior after temporarily removing
one another. The turn between them is determined by any minimal
column in between. -/
namespace Morgan.Bank.Road
open Sweep Comb Arches DiskWords

def turn (w : Word) : Int := (w.map riseOf).sum

@[simp] theorem turn_app (x y : Word) : turn (x++y) = turn x + turn y := by
  induction x with
  | nil => simp [turn]
  | cons a x ih => simp only [turn,List.cons_append,List.map_cons,List.sum_cons,Int.add_assoc] at ih ⊢; rw [ih]

@[simp] theorem turn_rev (x : Word) : turn x.reverse = turn x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.reverse_cons,turn_app,ih]
    simp [turn,Int.add_comm]

def grade (r : Road) := r.base 0 + turn r.word + r.base r.len

structure Visible (r : Road) : Prop where
  left : ∀ i, 0 < i → i < r.len → ¬r.contains i 0
  right : ∀ i, 0 < i → i < r.len → ¬r.contains i r.len

def maximal (r : Road) (k : Nat) := ∀ i, 0 < i → i < r.len → ¬r.contains i k

variable {r : Road} {i j k : Nat}

theorem letters_turn (r : Road) (k : Nat) :
    turn (r.letters 0 k) = total (fun j => riseOf (r.chart.step j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [letters_split r 0 k 1,turn_app,ih,total_step]
    simp [turn,letters,chart,Board.step,read]

theorem Good.angle (g : r.Good) (h : r.root 0) (e : r.leaf r.len) :
    r.base 0 + turn r.word = r.base r.len := by
  have d := g.legal.wind (g.outer h) (show r.len < r.chart.s.n from Nat.lt_succ_self _)
  rw [Board.ordinate,g.empty (Nat.le_refl _) e,Int.mul_zero,Int.add_zero] at d
  rw [word,letters_turn]
  exact d.symm

theorem Visible.start (v : r.Visible) (l : k < r.len) : (r.front k).root 0 := by
  intro i b e
  change i ≤ k at b
  by_cases h : i=0
  · subst i; exact Nat.lt_irrefl _ e.1
  exact v.left i (by omega) (by omega) e

theorem Visible.finish (v : r.Visible) (l : 0 < k) (_m : k ≤ r.len) :
    (r.retreat k).root 0 := by
  intro i b e
  change i ≤ r.len-k at b
  by_cases h : i=0
  · subst i; exact Nat.lt_irrefl _ e.1
  change r.contains (r.len-i) (r.len-0) at e
  rw [Nat.sub_zero] at e
  exact v.right _ (by omega) (by omega) e

theorem Good.grade_leaf (g : r.Good) (v : r.Visible) (l : 0 < k) (m : k < r.len)
    (e : r.leaf k) : r.grade = 2 * r.base k := by
  have u : (r.front k).leaf (r.front k).len :=
    fun _ a => e _ (Nat.le_trans a (Nat.le_of_lt m))
  have w : (r.retreat k).leaf (r.retreat k).len := by
    intro i _ h
    change r.contains (r.len-(r.len-k)) (r.len-i) at h
    rw [Nat.sub_sub_self (Nat.le_of_lt m)] at h
    exact e _ (Nat.sub_le _ _) h
  have a := (g.front (Nat.le_of_lt m)).angle (v.start m) u
  have b := (g.retreat (Nat.le_of_lt m)).angle (v.finish l (Nat.le_of_lt m)) w
  change r.base 0 + _ = r.base k at a
  change r.base (r.len-0) + _ = r.base (r.len-(r.len-k)) at b
  rw [Nat.sub_zero,Nat.sub_sub_self (Nat.le_of_lt m)] at b
  rw [grade,g.split (Nat.le_of_lt m),turn_app,turn_rev]
  omega

theorem Visible.both (v : r.Visible) (l : 0 < k) (m : k < r.len) (a : r.maximal k) :
    (r.front k).Visible ∧ (r.retreat k).Visible := by
  constructor
  · exact ⟨fun i b c => v.left _ b (Nat.lt_trans c m),
      fun i b c => a _ b (Nat.lt_trans c m)⟩
  constructor
  · intro i h t u
    change i < r.len-k at t
    change r.contains (r.len-i) (r.len-0) at u
    rw [Nat.sub_zero] at u
    exact v.right _ (by omega) (by omega) u
  intro i h t u
  change i < r.len-k at t
  change r.contains (r.len-i) (r.len-(r.len-k)) at u
  rw [Nat.sub_sub_self (Nat.le_of_lt m)] at u
  exact a _ (by omega) (by omega) u

theorem Good.split_grade (g : r.Good) (l : k ≤ r.len) :
    (r.front k).grade + (r.retreat k).grade = r.grade + 2 * r.base k := by
  unfold grade
  rw [g.split l,turn_app,turn_rev]
  change r.base 0 + _ + r.base k + (r.base (r.len-0) + _ + r.base (r.len-(r.len-k))) = _
  rw [Nat.sub_zero,Nat.sub_sub_self l]
  omega

end Morgan.Bank.Road
