import NoTransit

/-! A node with just one descendant carries the positive direction.
The descendant runs back through its arms. -/
namespace Morgan.Bank.Road
open Comb Sweep

structure Only (r : Road) (i j : Nat) : Prop where
  left : i < r.len
  right : j < r.len
  pulse : r.straight i
  goes : r.transit i j
  only : ∀ k, k < r.len → r.transit i k → k=j

variable {r : Road} {i j k : Nat}

theorem contains.trans (a : r.contains i j) (b : r.contains j k) : r.contains i k :=
  ⟨Nat.lt_trans a.1 b.1,Nat.lt_trans b.2 a.2⟩

theorem transit.trans (a : r.transit i j) (b : r.transit j k) : r.transit i k := by
  refine ⟨a.1.trans b.1,?_⟩
  rcases a.2 with ⟨x,y⟩|⟨x,y⟩ <;> rcases b.2 with ⟨w,z⟩|⟨w,z⟩
  · exact .inl ⟨x.trans w,y.trans z⟩
  · exact .inr ⟨x.trans w,y.trans z⟩
  · exact .inr ⟨x.trans z,y.trans w⟩
  exact .inl ⟨x.trans z,y.trans w⟩

theorem Good.side_at (g : r.Good) (l : i ≤ r.len) :
    r.side i = if i%2=0 then r.side 0 else !r.side 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [g.flip l,ih (by omega)]
    by_cases e : i%2=0 <;> simp [e,show (i+1)%2=0 ↔ ¬i%2=0 by omega]

theorem Good.onSame (g : r.Good) (l : i ≤ r.len) (u : j ≤ r.len) (f : i%2=j%2) :
    r.side i = r.side j := by rw [g.side_at l,g.side_at u,f]

theorem Only.bare (d : r.Only i j) (u : k < r.len) : ¬r.transit j k := by
  intro f
  have h := d.only k u (d.goes.trans f)
  subst k; exact no_self _ _ f

theorem Only.load (d : r.Only i j) : total (r.signal i) r.len = r.weight j := by
  suffices ∀ n, n ≤ r.len → total (r.signal i) n =
      if j<n then r.weight j else 0 by
    simpa only [d.right,if_true] using this r.len (Nat.le_refl _)
  intro n
  induction n with
  | zero => simp [total]
  | succ n ih =>
    intro l
    rw [total_step,ih (by omega)]
    by_cases e : n=j
    · subst n; simp [signal_on d.goes]
    have t : ¬r.transit i n := fun h => e (d.only n l h)
    simp only [signal_off t,Int.add_zero,show j<n+1 ↔ j<n by omega]

theorem nonzero_weight (r : Road) (i : Nat) : r.weight i ≠ 0 := by
  unfold weight Board.side
  split <;> split <;> decide

theorem Only.direction (d : r.Only i j) (g : r.Good) (h : r.Active) :
    r.dir i=true ∧ r.dir j=false ∧ r.weight j = -r.weight i := by
  have q := g.child d.left d.right d.pulse d.goes.2
  have m := (h _ d.left d.pulse).2
  rw [d.load] at m
  have z : r.dir i=true := by
    cases e : r.dir i
    · exact (nonzero_weight r j (by simpa [e] using m)).elim
    rfl
  exact ⟨z,(h.no_descendants d.right q (fun _ => d.bare)).1,by simpa [z] using m⟩

theorem Only.reverse (d : r.Only i j) (g : r.Good) (h : r.Active) :
    r.contains i (j+1) ∧ r.contains (i+1) j := by
  rcases d.goes.2 with ⟨a,b⟩|w
  · have s : r.chart.side i=r.chart.side j := by
      have m := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
      change (if r.dir i = r.face i then (1:Int) else -1) =
        (if r.dir j = r.face j then (1:Int) else -1)
      unfold side at m
      revert m
      cases r.dir i <;> cases r.dir j <;> cases r.face i <;> cases r.face j <;> decide
    have e : r.weight j=r.weight i := by
      simp only [weight,s,g.align d.left d.right d.pulse a b]
    have := (d.direction g h).2.2
    exact (nonzero_weight r j (by omega)).elim
  exact w

theorem Only.same (d : r.Only i j) (g : r.Good) (h : r.Active) :
    r.read i (i+1)=r.read j (j+1) := by
  have m := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
  have f := d.pulse
  have q := g.child d.left d.right d.pulse d.goes.2
  obtain ⟨p,s,_⟩ := d.direction g h
  obtain ⟨a,b⟩ := d.reverse g h
  have e := g.anti d.left d.right d.pulse a b
  unfold straight at f q
  simp only [read,glyph,← f,← q,p,s,side,e] at m ⊢
  revert m
  cases r.face i <;> cases r.face j <;>
    by_cases z : r.wall i false < r.wall (i+1) false <;> simp [z]

end Morgan.Bank.Road
