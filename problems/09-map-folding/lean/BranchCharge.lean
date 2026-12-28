import BranchSums

/-! Summing over the immediate negative children retains exactly
the transit charge. -/
namespace Morgan.Bank.Road
open Sweep

def Port (r : Road) (i j : Nat) := r.Direct i j ∧ r.dir j=false

variable {r : Road} {i j k a b : Nat}

theorem Good.collect_charge (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.Active) (f : Nat → Int)
    (h : ∀ k, k<r.len → r.Port i k → f k=r.weight k)
    (d : ∀ k, k<r.len → ¬r.Port i k → f k=0) :
    total f r.len=if r.dir i then -r.weight i else 0 := by
  classical
  let c := fun k => if r.Direct i k then (1:Int) else 0
  have e := g.collect l s (r.signal i) c (fun _ _ z => if_neg z)
    (fun _ _ z => signal_off z) (by
      intro k j _ _ w u
      have t : r.transit i j := by
        rcases u with rfl|t
        · exact w.1
        exact w.1.trans t
      simp [signal_on t,c,w]) a
  rw [← (a _ l s).2,e]
  apply total_same
  intro k b
  by_cases z : r.Direct i k
  · cases v : r.dir k
    · simp [h k b ⟨z,v⟩,c,z]
    simp [d k b (fun p => Bool.noConfusion (v.symm.trans p.2)),c,z]
  simp [d k b (fun p => z p.1),c,z]

theorem Good.has_port (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.Active) (u : r.dir i=true) :
    ∃ j, j<r.len ∧ r.Port i j := by
  apply Classical.byContradiction
  intro t
  have h := g.collect_charge l s a (fun _ => 0) (by
    intro k m d
    exact (t ⟨k,m,d⟩).elim) (fun _ _ _ => rfl)
  rw [total_nil (fun _ _ => rfl),if_pos u] at h
  exact nonzero_weight r i (by omega)

theorem Good.sole_charge (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.Active) (m : j<r.len) (w : r.Port i j)
    (u : ∀ k, k<r.len → r.Port i k → k=j) :
    r.dir i=true ∧ r.weight j = -r.weight i := by
  let f : Nat → Int := fun k => if k=j then r.weight k else 0
  have h := g.collect_charge l s a f (fun k b d => if_pos (u k b d))
    (fun k _ t => if_neg (show k≠j by rintro rfl; contradiction))
  rw [total_one m (fun _ _ e => if_neg e),if_pos rfl] at h
  cases v : r.dir i
  · rw [if_neg (by simp [v])] at h
    exact (nonzero_weight r j h).elim
  exact ⟨rfl,by simpa [v] using h⟩

theorem Good.other_port (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.Active) (m : j<r.len) (w : r.Port i j) (b : r.dir i=false) :
    ∃ k, k<r.len ∧ r.Port i k ∧ k≠j := by
  apply Classical.byContradiction
  intro t
  have h := g.sole_charge l s a m w (fun k u d =>
    Classical.byContradiction (fun e => t ⟨_,u,d,e⟩))
  exact Bool.noConfusion (h.1.symm.trans b)

theorem limb.constant (h : limb i a) (p : r.straight i) : r.dir a = r.dir i := by
  rcases h with rfl|rfl
  · rfl
  exact p.symm

theorem transit.both (w : r.transit i j) (u : limb i a) :
    ∃ b, limb j b ∧ r.contains a b := by
  rcases u with rfl|rfl <;> rcases w.2 with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨_,.inl rfl,s⟩
  · exact ⟨_,.inr rfl,s⟩
  · exact ⟨_,.inr rfl,t⟩
  exact ⟨_,.inl rfl,t⟩

theorem Port.negative (d : r.Port i j) (g : r.Good) (l : i<r.len) (s : r.straight i)
    (m : j<r.len) (h : limb j b) : r.dir b=false :=
  (h.constant (g.child l m s d.1.1.2)).trans d.2

end Morgan.Bank.Road
