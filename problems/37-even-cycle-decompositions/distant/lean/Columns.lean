import Std

/- Binary columns on an arbitrary (possibly infinite) set of rows. -/
namespace Quartic.Columns
variable {R : Type}
abbrev Col (R : Type) := R → Bool

def Paired (L : List (Col R)) := ∃ d : List (Col R), L.Perm (d.flatMap fun x => [x,x])

def Orthogonal (L : List (Col R)) :=
  ∀ i j : R, (L.filter fun x => x i && x j).length % 2 = 0

theorem rowEven {L : List (Col R)} (o : Orthogonal L) (i : R) :
    (L.filter fun x => x i).length % 2 = 0 := by
  simpa using o i i

theorem discard {L D : List (Col R)} {x : Col R}
    (perm : L.Perm (x :: x :: D)) (o : Orthogonal L) : Orthogonal D := by
  intro i j
  have eq := (perm.filter (fun y => y i && y j)).length_eq
  have h := o i j
  rw [eq] at h
  cases a : x i && x j <;> simp [a] at h <;> omega

theorem equalOfTwo {Y : List (Col R)} (size : Y.length = 2)
    (rows : ∀ i : R, (Y.filter fun x => x i).length % 2 = 0) :
    ∃ x, Y = [x,x] := by
  match Y with
  | [] => contradiction
  | [_] => simp at size
  | x :: y :: tail =>
    have et : tail = [] := by simpa using size
    subst tail
    have xy : x = y := by
      funext i
      have h := rows i
      cases a : x i <;> cases b : y i <;> simp [a,b] at h ⊢
    exact ⟨x, by rw [xy]⟩

theorem extract {L : List (Col R)} (o : Orthogonal L)
    (pos : 0 < L.length) (even : L.length % 2 = 0) (size : L.length ≤ 6) :
    ∃ x D, L.Perm (x :: x :: D) := by
  match L with
  | [] => contradiction
  | [_] => contradiction
  | x :: y :: tail =>
    by_cases agree : x = y
    · exact ⟨x,tail, by rw [agree]⟩
    have dif : ∃ i, x i ≠ y i := by
      apply Classical.byContradiction
      intro no
      apply agree
      funext i
      exact Classical.byContradiction fun ne => no ⟨i,ne⟩
    obtain ⟨i,ne⟩ := dif
    let L := x :: y :: tail
    let Y := L.filter fun z => z i
    let N := L.filter fun z => !(z i)
    have perm : (Y ++ N).Perm L := List.filter_append_perm (fun z => z i) L
    have py : 0 < Y.length := by
      apply List.length_filter_pos_iff.mpr
      cases a : x i <;> cases b : y i <;> simp [a,b] at ne
      · exact ⟨y, by simp [L], b⟩
      · exact ⟨x, by simp [L], a⟩
    have pn : 0 < N.length := by
      apply List.length_filter_pos_iff.mpr
      cases a : x i <;> cases b : y i <;> simp [a,b] at ne
      · exact ⟨x, by simp [L], by simp [a]⟩
      · exact ⟨y, by simp [L], by simp [b]⟩
    have hy : Y.length % 2 = 0 := rowEven o i
    have sl : Y.length + N.length = (x :: y :: tail).length := by
      have h := perm.length_eq
      rw [List.length_append] at h
      exact h
    have ry : ∀ j, (Y.filter fun z => z j).length % 2 = 0 := by
      intro j
      unfold Y
      rw [List.filter_filter]
      exact o j i
    rcases show Y.length = 2 ∨ N.length = 2 by omega with a|b
    · obtain ⟨z,hz⟩ := equalOfTwo a ry
      exact ⟨z,N, by rw [hz] at perm; exact perm.symm⟩
    · have rn : ∀ j, (N.filter fun z => z j).length % 2 = 0 := by
        intro j
        have e := (perm.filter (fun z => z j)).length_eq
        rw [List.filter_append, List.length_append] at e
        have both := rowEven (L := L) o j
        have first := ry j
        omega
      obtain ⟨z,hz⟩ := equalOfTwo b rn
      have p : (N ++ Y).Perm L := List.perm_append_comm.trans perm
      exact ⟨z,Y, by rw [hz] at p; exact p.symm⟩

/-- Pair all positions of a self-orthogonal binary code of even length at most six. -/
theorem pairAll {L : List (Col R)} (o : Orthogonal L)
    (even : L.length % 2 = 0) (size : L.length ≤ 6) : Paired L := by
  by_cases empty : L.length = 0
  · exact ⟨[], by rw [List.length_eq_zero_iff.mp empty]; exact List.Perm.refl _⟩
  obtain ⟨x,D,p⟩ := extract o (by omega) even size
  have len : L.length = D.length + 1 + 1 := p.length_eq
  obtain ⟨d,hd⟩ := pairAll (discard p o) (by omega) (by omega)
  exact ⟨x :: d,p.trans (.cons x (.cons x hd))⟩
termination_by L.length
decreasing_by omega

end Quartic.Columns
