import GateFree

/-! Rank induction on the zero covering states. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

theorem last_before (P : Nat → Prop) (h : ∃ z, z<n ∧ P z) :
    ∃ z, z<n ∧ P z ∧ ∀ y, y<n → P y → y≤z := by
  induction n with
  | zero => obtain ⟨_,l,_⟩ := h;omega
  | succ n ih =>
    by_cases v : P n
    · exact ⟨n,by omega,v,fun _ u _ => by omega⟩
    obtain ⟨k,l,t⟩ := h
    have m : k<n := by
      have : k≠n := by rintro rfl;contradiction
      omega
    obtain ⟨y,b,c,w⟩ := ih ⟨_,m,t⟩
    refine ⟨_,by omega,c,?_⟩
    intro j u h
    have : j≠n := by rintro rfl;contradiction
    exact w _ (by omega) h

theorem Good.last_wall (g : r.Good)
    (h : ∃ k, 0<k ∧ k<r.len ∧ ∃ a, r.wall k a < z) :
    ∃ k, 0<k ∧ k<r.len ∧ r.lo k < z ∧ ∃ a, r.Beside z k a := by
  let P := fun y => ∃ k, 0<k ∧ k<r.len ∧ ∃ a, r.wall k a=y
  have t : ∃ y, y<z ∧ P y := by
    obtain ⟨k,u,v,a,b⟩ := h
    exact ⟨_,b,k,u,v,a,rfl⟩
  obtain ⟨x,l,⟨k,u,v,a,e⟩,w⟩ := last_before P t
  subst x
  refine ⟨k,u,v,by unfold lo;cases a <;> omega,a,?_⟩
  intro j m b d q
  have r1 := g.ne (Nat.le_of_lt b) (Nat.le_of_lt v) q
  have r2 := fun t => w (r.wall j d) t ⟨j,m,b,d,rfl⟩
  unfold bit
  split <;> split <;> first | rfl | (have := r2 (by omega);omega) | omega

theorem Core.vanishing (c : r.Core) (h : r.LevelFree z) : r.rowCount false z=0 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases d : ∃ k, 0<k ∧ k<r.len ∧ ∃ a, r.wall k a < z
    · obtain ⟨k,u,v,l,a,s⟩ := c.good.last_wall d
      have w := h.side c u v s
      obtain ⟨j,x,y,p,q,e⟩ :
          ∃ j, 0<j ∧ j<r.len ∧ r.InRun k j ∧ r.dir j=true ∧ r.lo j<z := by
        cases t : r.dir k
        · obtain ⟨j,b,m,d,f,w1⟩ := w.enclosing c u v t
          exact ⟨_,b,m,d,f,Nat.lt_trans w1.1 l⟩
        exact ⟨k,u,v,fun _ _ _ => Iff.rfl,t,l⟩
      have t := (p.carry c u v x y w).left c x y q
      have f : ∃ b, r.Beside (r.lo j) j b := by
        rw [lo,Nat.min_def]
        split <;> exact ⟨_,Beside.at_wall _ _ _⟩
      obtain ⟨b,r2⟩ := f
      rw [h.row c s u v,p.move_count c (Nat.le_of_lt v) (Nat.le_of_lt y) false,
        ← t.row c r2 x y]
      exact ih _ e t
    apply inside_nil c.ends.1
    intro k u v
    have e : ¬r.wall k false < z := fun l => d ⟨k,u,v,false,l⟩
    simp [rowTerm,bit,e]

theorem Core.free_wall (c : r.Core) (a : Bool) (t : r.external k) :
    r.LevelFree (r.wall k a) := by
  intro i l p
  have b : k≤r.len := by unfold external at t;omega
  have w (u : Nat) (m : u<r.len) (f : r.straight u) :
      2*r.traceAt k u = r.indexAt k := by
    have y := c.index_eq m f b
    rw [t.at_zero _ m f,wind_zero,Int.zero_add] at y
    exact y
  have h := w i l p
  have v := w 0 c.ends.1 c.first
  rw [traceAt] at h
  rw [traceAt,total_step,total] at v
  rw [inside_same (g:=r.around k) (by omega) (by
    intro j x y
    exact c.good.fiber b (by omega) (by unfold external at t;omega) a),insideSum]
  have := c.bound
  unfold external at t
  split at h <;> split at v <;> omega

theorem Core.boundary_count (c : r.Core) (a b : Bool) (t : r.external k) :
    r.rowCount b (r.wall k a)=0 := by
  have w := c.free_wall a t
  cases b
  · exact c.vanishing w
  exact (w.count c).trans (c.vanishing w)

#print axioms Core.boundary_count

end Morgan.Bank.Road
