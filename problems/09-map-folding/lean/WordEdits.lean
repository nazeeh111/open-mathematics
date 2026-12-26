import OpenCap

/-! The effect of replacing one corner, or inserting a neutral word at
one slot. The sign stored at a slot depends only on the prefix. -/
namespace Morgan.DiskWords
open Sweep

def step (p : Bool) (a : Nat) := if a < 2 then p else !p
def run (p : Bool) (x : Word) := x.foldl step p

variable {x y z v w : Word} {a b : Nat} {p q : Bool} {s : Int}
@[simp] theorem run_nil (p : Bool) : run p [] = p := rfl
@[simp] theorem run_cons (p : Bool) (a : Nat) (x : Word) : run p (a::x) = run (step p a) x := rfl
@[simp] theorem run_cat (p : Bool) (x y : Word) : run p (x++y) = run (run p x) y :=
  List.foldl_append

@[simp] theorem twice (p : Bool) (a : Nat) : step (step p a) a = p := by
  unfold step; split <;> simp

theorem run_inv (p : Bool) (x : Word) : run (run p x) x.reverse = p := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih => simp [ih]

theorem run_back (e : run p x = q) : run q x.reverse = p := e ▸ run_inv p x

theorem Cap.endSign (c : Cap x s) : run true x = false := by
  induction c with
  | leaf => rfl
  | skip _ h ih => simp [ih,step,h]
  | pass _ h ih => simp [step,h,ih]
  | split _ _ ih jh => simp [ih,step,jh]
  | raise _ _ ih jh => simp [step,run_back ih,jh]
  | lower _ _ ih jh => simp [ih,run_back jh,step]

theorem Upper.endSign (c : Upper x) : run true x = true := by
  induction c with
  | nil => rfl
  | mark _ h ih => simp [ih,step,h]
  | after _ h ih => simp [ih,h.endSign,step]
  | before _ h ih => simp [ih,step,run_back h.endSign]

theorem Loose.endSign (c : Loose x s) : run false x = false := c.base.endSign

inductive GapFill : Bool → Word → Prop where
  | cr {p} : GapFill p [2,3]
  | rc {p} : GapFill p [3,2]
  | lower {w} : Loose w 0 → GapFill false w

def Decor (p : Bool) (x : Word) := if p then Cap x 0 else Cap x.reverse 0

theorem GapFill.rev (h : GapFill p x) : GapFill p x.reverse := by
  cases h with
  | cr => exact .rc
  | rc => exact .cr
  | lower h => exact .lower h.rev

theorem Decor.rev (h : Decor p x) : Decor (!p) x.reverse := by
  cases p <;> simp_all [Decor]

theorem GapFill.floor (h : GapFill false x) : Loose x 0 := by
  cases h with
  | cr => exact .after .nil .leaf
  | rc => exact .before .nil .leaf
  | lower h => exact h

theorem GapFill.upper (h : GapFill true x) : Upper x := by
  cases h with
  | cr => exact .after .nil .leaf
  | rc => exact .before .nil .leaf

theorem GapFill.finish (h : GapFill p x) : run p x = p := by
  cases p
  · exact h.floor.endSign
  · exact h.upper.endSign

theorem GapFill.right (h : GapFill false x) (a : Cap y s) : Cap (y++x) s := by
  simpa using Loose.fill a h.floor

theorem GapFill.left (h : GapFill true x) (a : Cap y s) : Cap (x++y) s := by
  have L {w} (b : Cap w 0) : Cap (x++w) 0 := by
    cases h with
    | cr => exact .split .leaf b
    | rc => exact .raise .leaf (by simpa)
  induction a with
  | @skip w s b _ m ih => rw [← List.append_assoc]; exact .skip ih m
  | split _ k ih _ => rw [← List.append_assoc]; exact .split ih k
  | lower _ k ih _ => rw [← List.append_assoc,← List.append_assoc]; exact .lower ih k
  | leaf => exact L .leaf
  | pass a b _ => exact L (.pass a b)
  | raise a b _ _ => exact L (.raise a b)

inductive Edit : Bool → Word → Word → Prop where
  | insert {p w z} (h : GapFill p z) : Edit p w (z++w)
  | bud {p w z} (h : Decor p z) : Edit p (2::w) (z++w)
  | next {p a x y} (h : Edit (step p a) x y) : Edit p (a::x) (a::y)

theorem Edit.right (h : Edit p x y) (z : Word) : Edit p (x++z) (y++z) := by
  induction h with
  | insert h => rw [List.append_assoc]; exact .insert h
  | bud h => rw [List.append_assoc]; exact .bud h
  | next _ ih => exact .next ih

theorem Edit.left (z : Word) (h : Edit (run p z) x y) : Edit p (z++x) (z++y) := by
  induction z generalizing p with
  | nil => exact h
  | cons _ _ ih => exact .next (ih h)

theorem Edit.back (h : Edit p x y) : Edit (run p x) x.reverse y.reverse := by
  induction h with
  | @insert p w z h =>
    rw [List.reverse_append]
    have k : Edit (run (run p w) w.reverse) [] z.reverse := by
      rw [run_inv]
      simpa using Edit.insert (w:=[]) h.rev
    simpa using Edit.left w.reverse k
  | @bud p w z h =>
    rw [List.reverse_cons,List.reverse_append,run_cons]
    have k : Edit (run (run (step p 2) w) w.reverse) [2] z.reverse := by
      rw [run_inv]
      simpa [step] using Edit.bud (w:=[]) h.rev
    exact Edit.left w.reverse k
  | next _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.right _

theorem Edit.rev (h : Edit p x y) (e : run p x = q) : Edit q x.reverse y.reverse := e ▸ h.back

theorem Edit.cut (h : Edit p (x++y) w) :
    (∃ u, Edit p x u ∧ w=u++y) ∨ (∃ v, Edit (run p x) y v ∧ w=x++v) := by
  induction x generalizing p w with
  | nil => exact .inr ⟨_,h,rfl⟩
  | cons a x ih =>
    change Edit p (a::(x++y)) w at h
    cases h with
    | insert h => exact .inl ⟨_,.insert h,by simp⟩
    | bud h => exact .inl ⟨_,.bud h,by simp⟩
    | next h =>
      rcases ih h with ⟨u,t,rfl⟩|⟨u,t,rfl⟩
      · exact .inl ⟨_,.next t,rfl⟩
      exact .inr ⟨_,t,rfl⟩

theorem Edit.head (h : Edit p (a::x) y) (m : a ≠ 2) :
    (∃ z, GapFill p z ∧ y=z++a::x) ∨ (∃ z, Edit (step p a) x z ∧ y=a::z) := by
  cases h with
  | insert k => exact .inl ⟨_,k,rfl⟩
  | bud => contradiction
  | next k => exact .inr ⟨_,k,rfl⟩

theorem Edit.tail (h : Edit p (x++[a]) y) (m : a ≠ 2) :
    (∃ z, GapFill (step (run p x) a) z ∧ y=(x++[a])++z) ∨ (∃ z, Edit p x z ∧ y=z++[a]) := by
  have q := h.back
  simp at q
  rcases q.head m with ⟨z,k,t⟩|⟨z,k,t⟩
  · exact .inl ⟨z.reverse,k.rev,by simpa using congrArg List.reverse t⟩
  have c := k.back
  simp only [twice,run_inv,List.reverse_reverse] at c
  exact .inr ⟨z.reverse,c,by simpa using congrArg List.reverse t⟩

end Morgan.DiskWords
