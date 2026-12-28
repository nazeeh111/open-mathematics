import WindowSupport

/-! The tests below involve only a bounded range of pulse coordinates.
An intervening run consists entirely of turns and needs no partner. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y h l t : Nat}

/-- After discarding an initial and a final string of turns, the
remaining interval is raised or has constant boundary values. -/
def WindowTest (r : Road) (i j : Nat) :=
  (∀ k, i ≤ k → k < j → ¬r.straight k) ∨
  ∃ x y, i ≤ x ∧ y < j ∧ r.InRun i x ∧ r.InRun (y+1) j ∧
    r.Window x y ∧ (r.ConstantAt x y x ∨ r.Raised x y)

theorem InRun.support (p : r.InRun i j) (l : i≤j) (h : j≤r.len) :
    r.SegmentSupport i j := by
  apply SegmentSupport.ground r l
  intro k u v w
  have := (p k (by omega) w).mp u
  omega

theorem Stuck.part (s : r.Stuck i j) (d : r.Residual)
    (l : i≤x) (u : y≤j+1) (a : x≤y)
    (v : y-x<j+1-i) (w : r.WindowTest x y) :
    r.SegmentSupport x y := by
  have b := s.bound
  rcases w with w|⟨m,n,g,f,e,h,q,z⟩
  · exact SegmentSupport.ground r a (fun k g h p => (w k g h p).elim)
  have o := q.order
  have w : r.SegmentSupport m (n+1) := by
    rcases z with z|z
    · exact q.support d (by omega) z
    exact s.shorter _ _ (by omega) z
  exact ((e.support g (by omega)).join w g (by omega)).join
    (h.support f (by omega)) (by omega) f

theorem Stuck.no_split (s : r.Stuck i j) (d : r.Residual)
    (l : i<x) (u : x≤j)
    (p : r.WindowTest i x) (q : r.WindowTest x (j+1)) : False := by
  apply s.fails
  exact (s.part d (Nat.le_refl i) (by omega) (by omega) (by omega) p).join
    (s.part d (by omega) (Nat.le_refl _) (by omega) (by omega) q)
    (by omega) (by omega)

theorem Stuck.no_peel (s : r.Stuck i j) (d : r.Residual)
    (p : r.WindowTest (i+1) j) (e : r.UsableEnds i j) : False := by
  have l := s.lt d.active
  exact s.fails (e.apply l s.first s.last
    (s.part d (by omega) (by omega) l (by omega) p))

theorem Stuck.no_left (s : r.Stuck i j) (d : r.Residual)
    (p : r.WindowTest (i+1) (j+1)) (q : r.dir i=false) : False := by
  have l := s.lt d.active
  exact s.fails ((SegmentSupport.loose (fun _ => q)).join
    (s.part d (by omega) (Nat.le_refl _) (by omega) (by omega) p)
    (Nat.le_succ _) (by omega))

theorem Stuck.no_right (s : r.Stuck i j) (d : r.Residual)
    (p : r.WindowTest i j) (q : r.dir j=false) : False := by
  have l := s.lt d.active
  exact s.fails ((s.part d (Nat.le_refl _) (by omega) (by omega) (by omega) p).join
    (SegmentSupport.loose (fun _ => q)) (by omega) (Nat.le_succ _))

theorem Residual.window_obstruction (d : r.Residual) :
    ∃ i j, r.Stuck i j ∧ i<j ∧
      (∃ x, i<x ∧ x≤j ∧ r.dir x=true ∧ r.LowerConstant i j x) ∧
      (∀ x, i<x → x≤j → r.WindowTest i x → ¬ r.WindowTest x (j+1)) ∧
      (r.UsableEnds i j → ¬ r.WindowTest (i+1) j) ∧
      (r.dir i=false → ¬ r.WindowTest (i+1) (j+1)) ∧
      (r.dir j=false → ¬ r.WindowTest i j) := by
  obtain ⟨i,j,s⟩ := d.smallest_window
  have l := s.lt d.active
  exact ⟨_,_,s,l,s.toRaised.pole d.toCore l,fun _ a b => s.no_split d a b,
    fun e p => s.no_peel d p e,fun q p => s.no_left d p q,fun q p => s.no_right d p q⟩

#print axioms Residual.window_obstruction
end Morgan.Bank.Road
