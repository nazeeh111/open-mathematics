import WindowCuts

/-! The argument about the two ends needs only the total charge in
each descendant set. Here we isolate that part of activity. Later
we apply it on an actual subpath, which need not be active. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {m : Nat}

/-- A total is measured over this road only. There is no equation
for its initial heights. -/
def TotalLaw (r : Road) := ∀ i, i<r.len → r.straight i →
    total (r.signal i) r.len = if r.dir i then -r.weight i else 0

theorem Active.total_law (a : r.Active) : r.TotalLaw := fun _ l t => (a _ l t).2

theorem TotalLaw.subtree_total (a : r.TotalLaw) (l : k<r.len) (t : r.straight k) :
    total (r.subtree k) r.len=(if r.dir k then 0 else r.weight k) := by
  let f : Nat → Int := fun i => if k=i then r.weight k else 0
  have q : total f r.len=r.weight k := by
    rw [total_one l (fun i _ e => if_neg (Ne.symm e))]
    exact if_pos rfl
  rw [total_same (g:=fun j => f j + r.signal k j) (by
    intro j _
    by_cases h : k=j
    · subst j
      simp [f,subtree,signal_off (no_self _ _)]
    simp [f,h,subtree]),total_plus,q,a _ l t]
  split <;> omega

theorem Good.sum_branches (g : r.Good) (l : i<r.len) (s : r.straight i)
    (f c : Nat → Int) (h : ∀ k, k<r.len → ¬r.Direct i k → c k=0)
    (u : ∀ j, j<r.len → ¬r.transit i j → f j=0)
    (w : ∀ k j, k<r.len → j<r.len → r.Direct i k → r.touch k j →
      f j=c k * r.weight j) (a : r.TotalLaw) :
    total f r.len=total (fun k => c k * (if r.dir k then 0 else r.weight k)) r.len := by
  let v : Nat → Nat → Int := fun k j => c k * r.subtree k j
  have z : total f r.len=total (fun j => total (fun k => v k j) r.len) r.len := by
    apply total_same
    intro j m
    by_cases d : r.transit i j
    · obtain ⟨k,b,e,t⟩ := g.first_branch m d
      rw [total_one b (by
        intro y p n
        by_cases q : r.Direct i y
        · have r1 : ¬r.touch y j :=
            fun f1 => n (g.branch_unique l s m p b q e f1 t)
          simp [v,subtree_off r1]
        simp [v,h y p q]),w k j b m e t]
      simp [v,subtree_on t]
    rw [u j m d]
    symm
    apply total_nil
    intro k b
    by_cases q : r.Direct i k
    · have r1 : ¬r.touch k j := by
        rintro (rfl|t)
        · exact d q.1
        exact d (q.1.trans t)
      simp [v,subtree_off r1]
    simp [v,h k b q]
  rw [z,← total_switch v]
  apply total_same
  intro k b
  change total (fun j => c k * r.subtree k j) r.len=_
  rw [total_scale]
  by_cases q : r.Direct i k
  · rw [a.subtree_total b (g.child l b s q.1.2)]
  simp [h k b q]

theorem Good.sum_of_ports (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.TotalLaw) (f : Nat → Int)
    (h : ∀ k, k<r.len → r.Port i k → f k=r.weight k)
    (d : ∀ k, k<r.len → ¬r.Port i k → f k=0) :
    total f r.len=if r.dir i then -r.weight i else 0 := by
  classical
  let c := fun k => if r.Direct i k then (1:Int) else 0
  have e := g.sum_branches l s (r.signal i) c (fun _ _ z => if_neg z)
    (fun _ _ z => signal_off z) (by
      intro k j _ _ w u
      have t : r.transit i j := by
        rcases u with rfl|t
        · exact w.1
        exact w.1.trans t
      simp [signal_on t,c,w]) a
  rw [← a _ l s,e]
  apply total_same
  intro k b
  by_cases z : r.Direct i k
  · cases v : r.dir k
    · simp [h k b ⟨z,v⟩,c,z]
    simp [d k b (fun p => Bool.noConfusion (v.symm.trans p.2)),c,z]
  simp [d k b (fun p => z p.1),c,z]

theorem Good.find_negative_child (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.TotalLaw) (u : r.dir i=true) :
    ∃ j, j<r.len ∧ r.Port i j := by
  apply Classical.byContradiction
  intro t
  have h := g.sum_of_ports l s a (fun _ => 0) (by
    intro k m d
    exact (t ⟨k,m,d⟩).elim) (fun _ _ _ => rfl)
  rw [total_nil (fun _ _ => rfl),if_pos u] at h
  exact nonzero_weight r i (by omega)

theorem Good.only_negative_child (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.TotalLaw) (m : j<r.len) (w : r.Port i j)
    (u : ∀ k, k<r.len → r.Port i k → k=j) :
    r.dir i=true ∧ r.weight j = -r.weight i := by
  let f : Nat → Int := fun k => if k=j then r.weight k else 0
  have h := g.sum_of_ports l s a f (fun k b d => if_pos (u k b d))
    (fun k _ t => if_neg (show k≠j by rintro rfl; contradiction))
  rw [total_one m (fun _ _ e => if_neg e),if_pos rfl] at h
  cases v : r.dir i
  · rw [if_neg (by simp [v])] at h
    exact (nonzero_weight r j h).elim
  exact ⟨rfl,by simpa [v] using h⟩

theorem Good.another_negative_child (g : r.Good) (l : i<r.len) (s : r.straight i)
    (a : r.TotalLaw) (m : j<r.len) (w : r.Port i j) (b : r.dir i=false) :
    ∃ k, k<r.len ∧ r.Port i k ∧ k≠j := by
  apply Classical.byContradiction
  intro t
  have h := g.only_negative_child l s a m w (fun k u d =>
    Classical.byContradiction (fun e => t ⟨_,u,d,e⟩))
  exact Bool.noConfusion (h.1.symm.trans b)

#print axioms Good.only_negative_child
end Morgan.Bank.Road
