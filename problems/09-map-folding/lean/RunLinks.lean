import WindRange
import GateRows

/-! Moving the cut to a positive representative of the same run. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

theorem InRun.invariant {α : Type} (w : r.InRun j k) (l : j≤r.len) (m : k≤r.len) (f : Nat → α)
    (t : ∀ i, i<r.len → ¬r.straight i → f i=f (i+1)) : f j=f k := by
  suffices ∀ u v, u≤v → v≤r.len → r.InRun u v → f u=f v by
    rcases Nat.le_total j k with s|s
    · exact this j k s m w
    exact (this k j s l w.symm).symm
  intro u v
  induction v with
  | zero => intro h _ _;rw [show u=0 by omega]
  | succ v ih =>
    intro s e h
    by_cases q : u=v+1
    · rw [q]
    have p : ¬r.straight v := fun b => Nat.not_succ_le_self v
      ((h v e b).mp (show u≤v by omega))
    exact (ih (by omega) (by omega) (h.trans (across_run p).symm)).trans (t v e p)

theorem InRun.move_wind (w : r.InRun j k) (g : r.Good) (l : j≤r.len) (m : k≤r.len) :
    r.EqualWind j k := by
  intro i h p
  exact w.invariant l m (fun t => r.wind t i) (fun _ u b => g.across_turn u b _ h p)

theorem InRun.move_count (w : r.InRun j k) (g : r.Core) (l : j≤r.len) (m : k≤r.len)
    (a : Bool) : r.oppositeCount j a = r.oppositeCount k a :=
  w.invariant l m (fun t => r.oppositeCount t a) (fun _ u b => g.next_count u b a)

theorem InRun.carry (w : r.InRun j k) (c : r.Core) (u : 0<j) (l : j<r.len)
    (x : 0<k) (m : k<r.len) (h : r.LowerEmpty j) : r.LowerEmpty k :=
  c.carry_lower u l x m w (w.move_wind c.good (Nat.le_of_lt l) (Nat.le_of_lt m)) h

theorem witness_above {f : Nat → Int} (d : total f i < total f j) (l : i≤j) :
    ∃ k, i≤k ∧ k<j ∧ 0<f k := by
  induction j with
  | zero => rw [show i=0 by omega] at d;omega
  | succ j ih =>
    have b : i≠j+1 := fun h => by rw [h] at d;omega
    rw [total_step] at d
    by_cases q : 0<f j
    · exact ⟨j,by omega,by omega,q⟩
    obtain ⟨k,x,y,p⟩ := ih (by omega) (by omega)
    exact ⟨k,x,by omega,p⟩

theorem LowerEmpty.enclosing (h : r.LowerEmpty k) (c : r.Core)
    (u : 0<k) (v : k<r.len) (f : r.dir k=false) :
    ∃ j, 0<j ∧ j<r.len ∧ r.InRun k j ∧ r.dir j=true ∧ r.contains j k := by
  obtain ⟨x,a,b,d⟩ := previous r u c.first
  obtain ⟨y,m,n,w,z⟩ := following r v c.ends.2
  have r1 := h x (by omega) b
  have r2 := h y n w
  simp only [traceAt,lid,f,Bool.false_eq_true,if_false,ite_self,m,if_true,Int.add_zero,
    Nat.not_le_of_lt a] at r1 r2
  obtain ⟨j,l,t,e⟩ := witness_above (f:=r.around k) (i:=x+1) (j:=y+1)
    (by omega) (by omega)
  have q : r.InRun k j := by
    intro i g p
    have r3 := d i g p
    have r4 := z i g p
    omega
  refine ⟨j,by omega,by omega,q,?_,?_⟩
  · unfold around at e
    split at e
    · cases v1 : r.dir j <;> simp [v1] at e ⊢
    omega
  exact Classical.byContradiction (fun a => by rw [off_shadow a] at e;omega)

end Morgan.Bank.Road
