import CommonRun

/-! No run of turns separates every interior column from the exterior unless some step has just one strict descendant. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- The jumps at the two ends of the run differ by one if
the end is exterior, and agree otherwise. -/
theorem CommonRun.edge (u : r.CommonRun i j) (s : r.successive i j) :
    r.increment i i - r.increment i j = (if i=0 then 1 else 0) ∧
    r.increment j j - r.increment j i = (if j=r.len-1 then 1 else 0) := by
  have l := s.1
  have v := s.2.1
  constructor
  · split
    · next e =>
      subst i
      have t := u 1 (by omega) (by omega)
      simp only [runValue,increment,wind_zero,Nat.zero_add,Int.sub_zero] at t ⊢
      omega
    · next e =>
      rw [u.same (by omega : 0<i) (by omega)]
      omega
  split
  · next e =>
    have b := u j (by omega) v
    rw [increment,increment,show j+1=r.len by omega,wind_end v,wind_end (by omega : i<r.len)]
    unfold runValue at b
    omega
  · next e =>
    rw [u.same (by omega : 0<j) (by omega)]
    omega

theorem Branch.owns (b : r.Branch i) (c : r.Core) :
    r.increment i i = if r.dir i then 1 else 0 := by
  simp [free_increment c.active b (no_self r i)]

/-- With a common run the larger step must be negative. A
positive larger step and the smaller negative step would have
to occupy both ends, leaving no intermediate pulse. -/
theorem CommonRun.signs (u : r.CommonRun i j) (s : r.successive i j) (c : r.Core)
    (w : ∀ i j, ¬r.Only i j) (p : i%2=j%2) :
    r.dir i ≠ r.dir j ∧ (r.dir i=true → r.transit j i) ∧
    (r.dir j=true → r.transit i j) := by
  have a := s.1
  have b := s.2.1
  have x : r.Branch i := ⟨by omega,s.2.2.1⟩
  have y : r.Branch j := ⟨b,s.2.2.2.1⟩
  have z : r.dir i ≠ r.dir j := by
    intro e
    have t := (turn_gap_parity r (i:=i+1) (j:=j) a (fun _ h l => s.no_internal h l)).mp
      ((show r.dir i = r.dir (i+1) from x.pulse).symm.trans e)
    omega
  have g : i=0 → j=r.len-1 → False := by
    intro h f
    have t (k) (v : k<r.len) (l : r.straight k) : k=i ∨ k=j := by
      by_cases q : i<k ∧ k<j
      · exact (s.no_internal q.1 q.2 l).elim
      omega
    rcases u.nested s c w with l|l
    · apply w i j ⟨x.within,b,x.pulse,l,?_⟩
      intro k v o
      exact (t k v (c.good.child x.within v x.pulse o.2)).resolve_left (Ne.symm o.diff)
    apply w j i ⟨b,x.within,y.pulse,l,?_⟩
    intro k v o
    exact (t k v (c.good.child b v y.pulse o.2)).resolve_right (Ne.symm o.diff)
  obtain ⟨h,f⟩ := u.edge s
  rw [x.owns c] at h
  rw [y.owns c] at f
  refine ⟨z,?_,?_⟩
  · intro q
    apply (u.nested s c w).resolve_left
    intro t
    have m := c.active.passes x t
    have n := free_increment (k:=j) c.active x (fun r1 => no_self _ _ (t.trans r1))
    have y1 : r.dir j=false := by cases z1 : r.dir j <;> simp [z1,q] at z ⊢
    simp [q,n,show j≠i by omega,y1] at h f
    apply g <;> (try split at h) <;> (try split at f) <;> omega
  intro q
  apply (u.nested s c w).resolve_right
  intro t
  have m := c.active.passes y t
  have n := free_increment (k:=i) c.active y (fun r1 => no_self _ _ (t.trans r1))
  have x1 : r.dir i=false := by cases z1 : r.dir i <;> simp [z1,q] at z ⊢
  simp [q,n,show i≠j by omega,x1] at h f
  apply g <;> (try split at h) <;> (try split at f) <;> omega

theorem Branch.reverse_when_inside (c : r.Core) (x : r.Branch i)
    (y : r.Branch j) (t : r.transit j i) (q : r.dir i=true) (b : r.dir j=false)
    (w : r.increment i i-r.increment i j=0 ∨ r.increment i i-r.increment i j=1) :
    r.contains j (i+1) ∧ r.contains (j+1) i := by
  rw [x.owns c,if_pos q] at w
  have d := c.active.passes y t
  have v := c.active.weighted_change y.within y.pulse i
  have f : r.increment i j=1 := by omega
  unfold increment at f
  simp only [b,Bool.false_eq_true,if_false,f,Int.mul_one,signal_on t] at v
  exact c.good.reversed_arms y.within x.within y.pulse t (by omega)

theorem Core.no_common (c : r.Core) (w : ∀ i j, ¬r.Only i j)
    (s : r.successive i j) : ¬r.CommonRun i j := by
  intro u
  have a := s.1
  have b := s.2.1
  have x : r.Branch i := ⟨by omega,s.2.2.1⟩
  have y : r.Branch j := ⟨b,s.2.2.2.1⟩
  have t : i%2=j%2 := (u.nested s c w).elim (fun v => v.1) (fun v => v.1.symm)
  obtain ⟨z,h,f⟩ := u.signs s c w t
  obtain ⟨l,v⟩ := u.edge s
  have q : r.FacingDown i j := by
    cases p : r.dir i
    · have o : r.dir j=true := by cases o : r.dir j <;> simp [o,p] at z ⊢
      exact .inl ⟨f o,p,o,(Branch.reverse_when_inside c y x (f o) o p (by split at v <;> omega)).2⟩
    have o : r.dir j=false := by cases o : r.dir j <;> simp [o,p] at z ⊢
    exact .inr ⟨h p,o,p,(Branch.reverse_when_inside c x y (h p) p o (by split at l <;> omega)).1⟩
  have e := u (i+1) (by omega) (by omega)
  have k := s.2.2.2.2.move_wind c.good (by omega) (by omega) j b y.pulse
  have := q.flat c s
  unfold runValue at e
  omega

#print axioms Core.no_common
end Morgan.Bank.Road
