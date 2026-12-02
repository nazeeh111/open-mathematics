import Std

namespace QuaternaryFiveExample

/-- Choose the position of the minus and the two ordered-increasing positions
of the imaginary units. The two remaining positions are positive real units. -/
abbrev Choice := Nat × Nat × Nat

def rows : List Choice := (List.range 5).flatMap fun m =>
  (List.range 5).flatMap fun a => (List.range 5).filterMap fun b =>
    if m≠a ∧ m≠b ∧ a<b then some (m,a,b) else none

def entry (r : Choice) (k : Fin 5) : Int × Int :=
  if k.val=r.1 then (-1,0) else if k.val=r.2.1 ∨ k.val=r.2.2 then (0,1) else (1,0)

def product (u v : Int × Int) : Int × Int :=
  (u.1*v.1+u.2*v.2,u.1*v.2-u.2*v.1)

def gram (j k : Fin 5) : Int × Int :=
  let p := rows.map fun r => product (entry r j) (entry r k)
  ((p.map Prod.fst).sum,(p.map Prod.snd).sum)

def reduction (r : Choice) (k : Fin 5) : Int :=
  (entry r k).1+2*(entry r k).2

theorem thirty : rows.length=30 ∧ rows.Nodup := by decide +kernel

theorem orthogonal_columns (j k : Fin 5) :
    gram j k = if j=k then (30,0) else (0,0) := by
  revert j k; decide +kernel

theorem root : (2*2+1 : Int)%5=0 := by decide

theorem all_ones_dependence (r : Choice) (hr : r∈rows) :
    ((List.finRange 5).map (reduction r)).sum%5=0 := by
  have tested : rows.all (fun s => decide (((List.finRange 5).map (reduction s)).sum%5=0))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tested r hr)

def dot (r : Choice) (w : Fin 5 → Int) : Int :=
  ((List.finRange 5).map fun k => w k*reduction r k).sum

private def linearForm (w : Fin 5 → Int) (a b c d e : Int) : Int :=
  w 0*a+(w 1*b+(w 2*c+(w 3*d+(w 4*e+0))))

/-- Every relation in this example has all five coefficients equal modulo five. -/
theorem kernel_mod_five (w : Fin 5 → Int) (h : ∀ r∈rows, dot r w%5=0)
    (k : Fin 5) : w k%5=w 0%5 := by
  have cases : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  rcases cases k with e|e|e|e|e
  · rw [e]
  · rw [e]
    have a:=h (3,0,2) (by decide)
    change linearForm w 2 1 2 (-1) 1%5=0 at a
    have b:=h (3,1,2) (by decide)
    change linearForm w 1 2 2 (-1) 1%5=0 at b
    unfold linearForm at a b
    omega
  · rw [e]
    have a:=h (3,0,1) (by decide)
    change linearForm w 2 2 1 (-1) 1%5=0 at a
    have b:=h (3,1,2) (by decide)
    change linearForm w 1 2 2 (-1) 1%5=0 at b
    unfold linearForm at a b
    omega
  · rw [e]
    have a:=h (2,0,1) (by decide)
    change linearForm w 2 2 (-1) 1 1%5=0 at a
    have b:=h (2,1,3) (by decide)
    change linearForm w 1 2 (-1) 2 1%5=0 at b
    unfold linearForm at a b
    omega
  · rw [e]
    have a:=h (2,0,1) (by decide)
    change linearForm w 2 2 (-1) 1 1%5=0 at a
    have b:=h (2,1,4) (by decide)
    change linearForm w 1 2 (-1) 1 2%5=0 at b
    unfold linearForm at a b
    omega

#print axioms kernel_mod_five
#print axioms orthogonal_columns
#print axioms all_ones_dependence
end QuaternaryFiveExample
