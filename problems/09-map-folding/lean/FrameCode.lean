import WordPrograms
import FramedMap

/-!
# Bounded expressions for all the indices and bits

A tentative decode and the complete round-trip check only need
arithmetic, single-bit queries and one bounded universal test.
The converters do not run a folding algorithm.
-/
namespace MapFormats
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau

variable {X : Type} {ρ : X → State} {w : X → Word} {n i : X → Nat}

theorem count_code (h : Nat) (a : Calc ρ n) :
    Calc ρ (fun x => count h (n x)) :=
  ((Calc.k _ (h-1)).mul a).add ((Calc.k _ h).mul (a.sub (Calc.k _ 1)))

theorem raw_code (h : Nat) (a : Calc ρ n) (b : Calc ρ i) :
    Calc ρ (fun x => rawIndex h (n x) (i x)) := by
  have k := Calc.k ρ 1
  have d := ((Calc.k _ 2).mul a).sub k
  have c := (Calc.k _ (h-1)).mul a
  have z := b.sub c
  have t := a.sub k
  have r := z.div t
  have j := z.mod t
  exact (b.lt c).ite
    ((((b.div a).mul d).add ((Calc.k _ 2).mul (b.mod a))).add
      ((((b.mod a).add k).lt a).ite k (Calc.k _ 0)))
    ((r.mul d).add (((r.add k).lt (Calc.k _ h)).ite ((Calc.k _ 2).mul j) j))

theorem list_code (h : Nat) (a : Calc ρ n) (b : Calc ρ i) :
    Calc ρ (fun x => listIndex h (n x) (i x)) := by
  have k := Calc.k ρ 1
  have d := ((Calc.k _ 2).mul a).sub k
  have r := b.div d
  have t := b.mod d
  have j := t.div (Calc.k _ 2)
  have v := ((Calc.k _ (h-1)).mul a).add (r.mul (a.sub k))
  exact ((r.add k).lt (Calc.k _ h)).ite
    ((((t.mod (Calc.k _ 2)).eq k).or ((t.add k).eq d)).ite
      ((r.mul a).add j) (v.add j)) (v.add t)

private theorem opposite (b : Bool) : (!b).toNat=1-b.toNat := by cases b <;> rfl

theorem inspect_code (h : Nat) (a : Calc ρ n) (b : Reads ρ w) :
    Reads ρ (fun x => inspect h (n x) (w x)) := by
  have c := count_code h a
  refine ⟨c.congr (fun x => (inspect_size _ _ _).symm),?_⟩
  intro i hi
  have j := (((Calc.k _ 2).mul a).add (Calc.k _ 2)).add
    ((Calc.k _ 3).mul (list_code h a hi))
  refine (hi.lt c).select ((Calc.k _ 1).sub (b.bit j)) (Calc.k _ 0) ?_ ?_
  · intro x l
    have q : i x<(inspect h (n x) (w x)).size := by rw [inspect_size];exact l
    rw [in_range q]
    simp only [inspect,Array.getElem_ofFn,opposite,digit]
  intro x l
  exact off_end _ (by rw [inspect_size];exact l)

private theorem wrap_bit (h n j : Nat) (v : Word)
    (p : j<(wrap h n v).size) :
    digit (wrap h n v) j =
      let start := 2*n+1
      let t := j-start
      if j<start then (if j<2*n then 1 else 0)
      else if t%3=1 then 1-digit v (rawIndex h n (t/3))
      else if t%3=0 then 1 else 0 := by
  unfold wrap at *
  rw [digit,wire_at p,Option.getD_some]
  dsimp only
  split
  next => simp [Bool.toNat]
  next h0 =>
    rw [triple]
    have u : (j-(2*n+1))/3<(group h n v).length := by rw [wire_size] at p;omega
    split
    next =>
      rw [List.getElem?_eq_getElem u,Option.getD_some]
      simp only [group,List.getElem_ofFn,opposite,digit]
    next => simp [Bool.toNat]

theorem wrap_code (h : Nat) (a : Calc ρ n) (b : Reads ρ w) :
    Reads ρ (fun x => wrap h (n x) (w x)) := by
  have width := (Calc.k _ 2).mul a
  have k := Calc.k ρ 1
  have zero := Calc.k ρ 0
  have start := width.add k
  have size : Calc ρ (fun x => (wrap h (n x) (w x)).size) := by
    simp only [wrap,wire_size,group_length]
    exact start.add ((Calc.k _ 3).mul (count_code h a))
  refine ⟨size,?_⟩
  intro i hi
  have t := hi.sub start
  have j := t.div (Calc.k _ 3)
  have tag := t.mod (Calc.k _ 3)
  have bit := b.bit (raw_code h a j)
  have localBit := ((tag.eq k).ite (k.sub bit) ((tag.eq zero).ite k zero))
  exact (hi.lt size).select ((hi.lt start).ite ((hi.lt width).ite k zero) localBit) zero
    (fun x => wrap_bit _ _ _ _) (fun x => off_end _)

end MapFormats
