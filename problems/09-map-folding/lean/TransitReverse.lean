import TransitHeight

/-! The second traversal uses the reversed temporal indices.
All later transit contributions are thereby counted with the same
signed mark. -/
namespace Morgan.Bank.Road
open Sweep DiskWords

def rev (r : Road) := r.retreat 0
def bar (r : Road) (i : Nat) := r.len-(i+1)

variable {r : Road} {i j k : Nat}

theorem len_rev (r : Road) : r.rev.len=r.len := rfl
theorem Good.rev (g : r.Good) : r.rev.Good := g.retreat (Nat.zero_le _)
theorem Visible.rev (v : r.Visible) : r.rev.Visible := by
  constructor
  · intro i a b h
    change i < r.len at b
    exact v.right (r.len-i) (by omega) (by omega) h
  intro i a b h
  change i < r.len at b
  change r.contains (r.len-i) (r.len-r.len) at h
  rw [Nat.sub_self] at h
  exact v.left _ (by omega) (by omega) h

theorem bar_bound (l : i < r.len) : r.bar i < r.rev.len := by
  rw [len_rev]; unfold bar; omega

theorem bar_pair (l : i < r.len) : r.len-r.bar i = i+1 ∧ r.len-(r.bar i+1) = i := by
  unfold bar
  omega

theorem straight_back (l : i < r.len) (p : r.straight i) : r.rev.straight (r.bar i) := by
  obtain ⟨x,y⟩ := bar_pair l
  change r.dir (r.len-r.bar i) = r.dir (r.len-(r.bar i+1))
  rw [x,y]
  exact p.symm

theorem back_base (l : i < r.len) (p : r.straight i) :
    r.rev.base (r.bar i) = r.base i := by
  change r.base (r.len-r.bar i) = _
  rw [(bar_pair l).1,base,base,show r.dir (i+1)=r.dir i from p.symm]

theorem reverse_transit (l : i < r.len) (u : k < r.len) :
    r.rev.transit (r.bar i) (r.bar k) ↔ r.transit i k := by
  have f : (r.bar i)%2=(r.bar k)%2 ↔ i%2=k%2 := by unfold bar; omega
  obtain ⟨a,b⟩ := bar_pair l
  obtain ⟨c,d⟩ := bar_pair u
  have x (i j : Nat) :
      r.rev.contains i j = r.contains (r.len-i) (r.len-j) := rfl
  simp only [transit,spans,f,x,a,b,c,d]
  rw [and_comm (a:=r.contains (i+1) (k+1)),and_comm (a:=r.contains (i+1) k)]

theorem Good.paint_back (g : r.Good) (l : i < r.len) (p : r.straight i) :
    r.rev.paint (r.bar i) = r.paint i := by
  obtain ⟨x,y⟩ := bar_pair l
  have d := g.ne (i:=i) (j:=i+1) (a:=false) (b:=false) (by omega) l (.inl (by omega))
  change (if r.wall (r.len-r.bar i) false < r.wall (r.len-(r.bar i+1)) false
    then r.orientWall (r.len-r.bar i) else -r.orientWall (r.len-r.bar i)) = _
  rw [x,y,g.face_change l p,paint]
  split <;> split <;> first | rfl | omega

theorem Good.weight_back (g : r.Good) (l : i < r.len) :
    r.rev.weight (r.bar i) = r.weight i := by
  obtain ⟨x,y⟩ := bar_pair l
  have d := g.ne (i:=i) (j:=i+1) (a:=false) (b:=false) (by omega) l (.inl (by omega))
  change (if r.wall (r.len-r.bar i) false < r.wall (r.len-(r.bar i+1)) false
    then r.chart.side (r.len-r.bar i) else -r.chart.side (r.len-r.bar i)) = _
  rw [x,y,g.legal.reverse i (show i+1 < r.len+1 by omega),weight]
  split <;> split <;> first | rfl | omega

theorem Good.signal_back (g : r.Good) (l : i < r.len) (u : k < r.len) :
    r.rev.signal (r.bar i) (r.bar k) = r.signal i k := by
  by_cases q : r.transit i k
  · rw [signal_on q,signal_on ((reverse_transit l u).mpr q),g.weight_back u]
  rw [signal_off q,signal_off (by rwa [reverse_transit l u])]

end Morgan.Bank.Road
