import CutSupport

/-! Reading selected steps in chronological order. A split at a selected step gives the two intervals on either side with their original indices. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {x y : Nat} {v w : List Nat}

open Classical in
noncomputable def chosen (A : Nat → Prop) (x y : Nat) : List Nat :=
  (List.range' x (y-x)).filter (fun i => decide (A i))

theorem chosen.mem :
    i ∈ chosen A x y ↔ x≤i ∧ i<y ∧ A i := by
  simp [chosen,List.mem_range']
  constructor
  · rintro ⟨⟨j,_,e⟩,u⟩
    exact ⟨by omega,by omega,u⟩
  rintro ⟨h,l,u⟩
  exact ⟨⟨i-x,by omega,by omega⟩,u⟩

theorem chosen.absent (a : chosen A x y=[]) (i : Nat) (l : x≤i) (h : i<y) : ¬A i := by
  intro z
  have m := chosen.mem.mpr ⟨l,h,z⟩
  rw [a] at m
  cases m

theorem chosen.append (A : Nat → Prop) (l : x≤i) (h : i≤y) :
    chosen A x y = chosen A x i ++ chosen A i y := by
  unfold chosen
  conv => lhs; rw [show y-x=i-x+(y-i) by omega,← List.range'_append_1,
    Nat.add_sub_of_le l,List.filter_append]

theorem chosen.head (l : x<y) (a : A x) : chosen A x y=x::chosen A (x+1) y := by
  unfold chosen
  rw [show y-x=(y-(x+1))+1 by omega]
  simp [List.range',a]

theorem chosen.split (f : chosen A x y=v++i::w) :
    x≤i ∧ i<y ∧ A i ∧ chosen A x i=v ∧ chosen A (i+1) y=w := by
  obtain ⟨l,h,u⟩ := (chosen.mem (i:=i) (A:=A) (x:=x) (y:=y)).mp (by rw [f];simp)
  refine ⟨l,h,u,?_⟩
  rw [chosen.append A l (Nat.le_of_lt h),chosen.head h u] at f
  generalize e : chosen A x i=t at f
  have left : ∀ j ∈ t, j<i := by
    rintro j m
    rw [← e] at m
    exact (chosen.mem.mp m).2.1
  have right : ∀ j ∈ chosen A (i+1) y, i<j := fun _ m => (chosen.mem.mp m).1
  clear e
  induction t generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,(List.cons.inj f).2⟩
    | cons a v =>
      have m := (List.cons.inj f).2
      exact (Nat.lt_irrefl _ (right i (by rw [m]; simp))).elim
  | cons a t ih =>
    cases v with
    | nil =>
      have q := (List.cons.inj f).1
      exact (Nat.ne_of_lt (left a (by simp)) q).elim
    | cons b v =>
      obtain ⟨rfl,p⟩ := List.cons.inj f
      obtain ⟨m,n⟩ := ih p (fun j a => left j (by simp [a]))
      exact ⟨congrArg _ m,n⟩

end Morgan.Bank.Road
