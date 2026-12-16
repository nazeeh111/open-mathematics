import GridSegments

/-!
Changes of a strip direction are visible only at the corresponding
physical join. Each of the three creases at that join has the same
label. The join columns are strictly increasing, independent of direction.
-/
namespace ThreeRows.Cuts
open Columns Lift Transmission

variable {p : Program} {i j k r : Nat}

def reroute (p : Program) (d : Nat → Bool) : Program := {p with forward := d}

theorem sizes (p : Program) (d : Nat → Bool) :
    columns (reroute p d) = columns p ∧ before (reroute p d) = before p := ⟨rfl,rfl⟩

theorem ordered (p : Program) (h : i < j) : before p i < before p j := by
  have a : before p (i+1) ≤ before p j := mono (length p) h
  rw [more] at a
  have := pass_size p i
  omega

/-- Index of the column immediately before the join, counted from zero. -/
def cut (p : Program) (i : Nat) := before p (i+1) - 1

theorem exists_cut (p : Program) {i : Nat} (h : i+1 < p.p) :
    cut p i < columns p-1 ∧ cut p i % 2 = 1 ∧ cut p i + 1 = before p (i+1) := by
  have x := ordered p h
  have y : before p 0 < before p (i+1) := ordered p (by omega)
  have e := even_before p (i+1)
  unfold cut columns
  omega

theorem increasing (p : Program) (h : i < j) : cut p i < cut p j := by
  have x : before p (i+1) < before p (j+1) := ordered p (by omega)
  have y : before p 0 < before p (i+1) := ordered p (by omega)
  unfold cut
  omega

theorem south_fixed (p : Program) (d : Nat → Bool) :
    (assignment (reroute p d)).horizontalMountain = (assignment p).horizontalMountain := by
  funext e
  rcases e with ⟨a,b⟩
  have common (f : Program) (a b : Nat) :
      (localCell f a b).i = (locate (length f) f.p b).1 := rfl
  simp only [assignment,mountain,arrowBit,natural,atFace,Columns.direction,common,if_true]
  rfl

private theorem turn_sites (hi : i+1 < p.p) (hr : r < 3) (eq : k+1 = before p (i+1)) :
    localCell p r k = endCell p (i%2 == 1) i r ∧
    localCell p r (k+1) = endCell p (i%2 == 1) (i+1) r := by
  let d := i%2 == 1
  have a := (local_global (end_valid (f := p) (i := i) (by omega) hr d)).2.2
  have b := (local_global (end_valid hi hr d)).2.2
  have ends := ends_meet p i r
  have ea : col p (endCell p d i r) = k := Nat.succ.inj (ends.1.trans eq.symm)
  have eb : col p (endCell p d (i+1) r) = k+1 := ends.2.trans eq.symm
  rw [end_row,ea] at a
  rw [end_row,eb] at b
  exact ⟨a,b⟩

theorem label_at (hi : i+1 < p.p) (a : Fin 3) (b : Fin (columns p-1))
    (eq : b.val+1 = before p (i+1)) :
    (assignment p).verticalMountain (a,b) = ((i%2 == 0) == p.forward i) := by
  have pair := turn_sites hi a.isLt eq
  have even := even_before p (i+1)
  have par : (a.val+b.val)%2 = 1-a.val%2 := by omega
  simp only [assignment,mountain,Columns.even,arrowBit,natural,atFace,pair.1,pair.2,
    Columns.direction,end_index,end_row,show i ≠ i+1 by omega,if_false,
    Nat.min_eq_left (Nat.le_succ i),par,lowPass,Program.src,Program.dst,mirrorRow]
  have ai : a.val%2 = 0 ∨ a.val%2 = 1 := by omega
  have ii : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases ai with ai|ai <;> rcases ii with ii|ii <;>
    cases z : p.forward i <;> simp [ai,ii]

theorem edge_location (p : Program) (r : Nat) (hk : k+1 < columns p) :
    (localCell p r k).i = (localCell p r (k+1)).i ∨
    ∃ i, i+1 < p.p ∧ k+1 = before p (i+1) := by
  have h := found (w := length p) (n := p.p) (k := k) (Nat.lt_of_succ_lt hk)
  generalize locate (length p) p.p k = pair at h
  obtain ⟨i,t⟩ := pair
  change i < p.p ∧ t < length p i ∧ before p i + t = k at h
  by_cases ht : t+1 < length p i
  · left
    have a := locate_sums (length p) h.1 h.2.1
    have b := locate_sums (length p) h.1 ht
    change locate (length p) p.p (before p i + t) = _ at a
    change locate (length p) p.p (before p i + (t+1)) = _ at b
    rw [h.2.2] at a
    rw [← Nat.add_assoc,h.2.2] at b
    simp only [localCell,a,b]
  · have eq : k+1 = before p (i+1) := by rw [more]; omega
    unfold columns at hk
    have ne : i+1 ≠ p.p := fun e => by rw [e] at eq; omega
    exact .inr ⟨i,by omega,eq⟩

theorem same_pass (p : Program) (d : Nat → Bool) (a : Fin 3) (b : Fin (columns p-1))
    (e : (localCell p a.val b.val).i = (localCell p a.val (b.val+1)).i) :
    (assignment (reroute p d)).verticalMountain (a,b) =
      (assignment p).verticalMountain (a,b) := by
  have e' : (localCell (reroute p d) a.val b.val).i =
      (localCell (reroute p d) a.val (b.val+1)).i := e
  simp only [assignment,mountain,arrowBit,natural,atFace,Columns.direction,if_pos e,if_pos e']
  rfl

end ThreeRows.Cuts
