import RimShortcut

/-! On the first and last traversal of a projected edge the
exterior cuts agree. The signed charge is zero before the first
traversal and again after the last. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y h : Nat}

structure Extremes (r : Road) (p i j : Nat) : Prop where
  step : r.Central p
  bound : j<r.len
  first : r.Unbroken p i
  last : r.Unbroken p j
  early : ∀ k, k<i → ¬r.Unbroken p k
  late : ∀ k, j<k → k<r.len → ¬r.Unbroken p k

theorem Central.bounds (b : r.Central p) :
    ∃ i j, r.Extremes p i j := by
  obtain ⟨u,w,a⟩ := pick_first (r.Unbroken p) ⟨_,b.own⟩
  obtain ⟨v,g,t,h⟩ := last_before (r.Unbroken p) (n:=r.len) ⟨p,b.within,b.own⟩
  exact ⟨u,v,b,g,w,t,a,fun k l y z => Nat.not_le_of_gt l (h k y z)⟩

theorem Extremes.order (e : r.Extremes p i j) : i≤p ∧ p≤j :=
  ⟨Nat.le_of_not_gt fun l => e.early _ l e.step.own,
   Nat.le_of_not_gt fun h => e.late _ h e.step.within e.step.own⟩

theorem Central.constant (b : r.Central p) (c : r.Core)
    (l : x≤y) (u : y≤r.len)
    (off : ∀ k, x≤k → k<y → ¬r.Unbroken p k) :
    r.netCharge p x=r.netCharge p y := by
  induction y with
  | zero => rw [Nat.eq_zero_of_le_zero l]
  | succ y ih =>
    by_cases a : x=y+1
    · rw [a]
    rw [b.net_off c u (off _ (by omega) (by omega))]
    exact ih (by omega) (by omega) (fun k h w => off k h (by omega))

theorem Extremes.neutral (e : r.Extremes p i j) (c : r.Core) :
    r.netCharge p i=r.netCharge p (j+1) := by
  have b := e.step
  have := e.order
  have l := e.bound
  have a := b.constant c (Nat.zero_le i) (by omega) (fun _ _ v => e.early _ v)
  have w := b.constant c (show j+1≤r.len from l) (Nat.le_refl _)
    (fun _ f h => e.late _ f h)
  have t : r.AgreeOnCentral 0 r.len :=
    fun h v => (wind_zero _ _).trans (wind_end v.within).symm
  exact a.symm.trans ((t.net_eq b).trans w.symm)

theorem Extremes.same (e : r.Extremes p i j) (c : r.Core) :
    r.AgreeOnCentral i (j+1) := by
  have l := e.bound
  have := e.order
  obtain ⟨x,a,m⟩ := (e.first.paired c e.step.toBranch (by omega)).2 i (.inl rfl)
  obtain ⟨y,b,n⟩ := (e.last.paired c e.step.toBranch l).2 (j+1) (.inr rfl)
  have q : r.netCharge p x=r.netCharge p y :=
    (m.net_eq e.step).trans ((e.neutral c).trans (n.net_eq e.step).symm)
  have d := (e.step.net_move c e.step.within).mpr e.step.own
  have eq : x=y := by
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact (d q).elim |
      exact (d q.symm).elim
  subst y
  exact m.symm.trans n

#print axioms Extremes.same

end Morgan.Bank.Road
