import ArmDirection
import PhysicalCharge

/-! Select a column containing the least rank. Read both arms with
initial negative sign, preserving the physical witnesses. -/
namespace Morgan.Bank
open Comb Sweep ThreeRows.Rectangles Arches

def bottomRank (r : Layers) (i : Nat) := min (r ⟨0,i⟩) (r ⟨1,i⟩)

structure Rooted (v : Strip) where
  m : Sheet
  r : Layers
  agree : Agrees m v
  valid : Valid m r
  neg : v.dir 0 = false
  start : ∀ i, i < v.n → bottomRank r 0 ≤ bottomRank r i

variable {v : Strip} {m : Sheet} {w : Layers} {i j n k : Nat}

theorem minimum (f : Nat → Nat) (h : 0<n) : ∃ j, j<n ∧ ∀ i, i<n → f j ≤ f i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases b : 0<n
    · obtain ⟨j,a,l⟩ := ih b
      by_cases e : f j ≤ f n
      · exact ⟨j,by omega,fun i u => if d : i<n then l i d else by rw [show i=n by omega]; exact e⟩
      refine ⟨n,by omega,?_⟩
      intro i u
      by_cases d : i<n
      · have := l i d; omega
      rw [show i=n by omega]
      exact Nat.le_refl _
    exact ⟨0,by omega,by intro i hi; rw [show i=0 by omega]; exact Nat.le_refl _⟩

theorem splitAt (a : Agrees m v) (t : Valid m w) :
    ∃ k, k < v.n ∧ Nonempty (Rooted (right v k)) ∧ Nonempty (Rooted (left v k)) := by
  obtain ⟨k,b,g⟩ := minimum (bottomRank w) a.nonempty
  have hk : k < m.width := by rw [a.cols]; exact b
  have q := forwards hk
  rw [a.cols] at q
  refine ⟨k,b,⟨⟨_,_,agreeRight a b,q.preserve t,right_neg _ _,?_⟩⟩,
    ⟨⟨_,_,agreeLeft a b,(backwards hk).preserve t,left_neg _ _,?_⟩⟩⟩
  · intro i hi
    change i<v.n-k at hi
    exact g (k+i) (by omega)
  intro i _
  exact g (k-i) (by omega)

def Rooted.board (a : Rooted v) := direct a.r v

theorem Rooted.legal (a : Rooted v) : a.board.Legal :=
  direct_legal a.agree a.valid

theorem Rooted.seam (a : Rooted v) (hi : i < v.n) (hj : j < v.n) (e : i ≠ j) :
    Apart (a.board.x i) (a.board.y i) (a.board.x j) (a.board.y j) := by
  have wall (k : Nat) (b : k < v.n) := Edge.down (m:=a.m) (r:=0) (c:=k)
    (by rw [a.agree.rows]; decide) (by rwa [a.agree.cols])
  apply apart_of a.valid (wall i hi) (wall j hj) (ends_of ..) (ends_of ..) <;>
    exact off a.agree a.valid (by decide) (by decide) hi hj e

theorem Rooted.outer (a : Rooted v) : a.board.exterior := by
  intro i lo hi
  change i < v.n at hi
  have p := a.agree.nonempty
  have r := a.seam hi p (by omega)
  have f := a.start i hi
  change min (a.board.x 0) (a.board.y 0) ≤ min (a.board.x i) (a.board.y i) at f
  have x : a.board.x i ≠ a.board.x 0 := off a.agree a.valid (by decide) (by decide) hi p (by omega)
  have y : a.board.y i ≠ a.board.x 0 := off a.agree a.valid (by decide) (by decide) hi p (by omega)
  unfold Apart inside at r
  unfold Board.probe bit
  split <;> split <;> omega

theorem Rooted.formula (a : Rooted v) (hi : i < v.n) :
    1 + total (fun j => riseOf (a.board.step j)) i = a.board.terminal i + 2*a.board.load i := by
  have z := a.legal.wind a.outer hi
  have q : a.board.terminal 0 = 1 := by simp [Board.terminal,board,direct,a.neg]
  rw [q] at z
  exact z.symm

#print axioms Rooted.formula
end Morgan.Bank
