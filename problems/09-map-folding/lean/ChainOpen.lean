import ChainIntervals

/-! Read a boundary from an exterior column to a terminal leaf.
In the visible case of grade two we can now use the matching directly. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

private theorem by_leaf (f : r.LinearRays) (g : r.Good) (v : r.Visible) (q : r.grade=0) (m : 1 < r.len)
    (ih : ∀ s : Road, s.len < r.len → s.Good → s.LinearRays → s.OuterLeaf)
    (t : r.dir r.len=true) : r.Through := by
  obtain ⟨k,l,u,e⟩ := g.interior_leaf v m
  have p := g.polarity v l u e q
  have a : (r.front k).leaf (r.front k).len :=
    fun _ h => e _ (Nat.le_trans h (Nat.le_of_lt u))
  have b : (r.retreat k).leaf (r.retreat k).len := by
    intro i _ h
    change r.contains (r.len-(r.len-k)) (r.len-i) at h
    rw [Nat.sub_sub_self (Nat.le_of_lt u)] at h
    exact e _ (Nat.sub_le _ _) h
  have d : (r.retreat k).dir (r.retreat k).len = true := by
    change r.dir (r.len-(r.len-k)) = _
    rwa [Nat.sub_sub_self (Nat.le_of_lt u)]
  have y := ih (r.front k) u (g.front (Nat.le_of_lt u)) (f.front (Nat.le_of_lt u)) (v.start u) a p
  have z := ih (r.retreat k) (by change r.len-k < r.len; omega)
    (g.retreat (Nat.le_of_lt u)) (f.retreat _) (v.finish l (by omega)) b d
  have n : (r.retreat k).pad 0 = [] := if_pos (by change r.dir (r.len-0)=_; simpa)
  rw [passage,n,List.nil_append] at z
  rw [Through,if_pos t,passage,g.split (Nat.le_of_lt u),← List.append_assoc]
  exact y.join z.rev

def ShortChains (r : Road) := ∀ s : Road, s.len < r.len → s.Good → s.LinearRays → s.Exteriors ∧ s.OuterLeaf

private theorem on_pole (d1 : r.LinearRays) (g : r.Good) (ih : r.ShortChains) : r.OuterLeaf := by
  intro u w a
  have h : r.Reaches := g.angle u w
  by_cases j : r.len ≤ 1
  · have b := tiny j h
    rwa [Through,if_pos a] at b
  obtain ⟨k,l,m,v⟩ := extremal (show 1<r.len by omega)
  have d := Nat.le_of_lt m
  have f := g.front d
  have b := g.rest d
  obtain ⟨y,z⟩ := toLeaf w l m v
  have x : (r.front k).Visible :=
    ⟨fun i _ t => u i (Nat.le_trans (Nat.le_of_lt t) d),
      fun i s t => v i s (Nat.lt_trans t m)⟩
  have p : (r.rest k).dir (r.rest k).len=true := by
    change r.dir (k+(r.len-k))=_
    rwa [Nat.add_sub_of_le d]
  have e := (ih (r.front k) m f (d1.front d)).1 x l (split_left d h (b.angle y z))
  exact joinOpen d ((ih (r.rest k) (by change r.len-k < r.len; omega) b (d1.rest k)).2 y z p) e

private theorem on_peaks (d1 : r.LinearRays) (g : r.Good) (ih : r.ShortChains)  :
    r.Exteriors := by
  intro v l h
  by_cases j : r.len ≤ 1
  · exact tiny j h
  have m : 1 < r.len := by omega
  have a := reaches_grade.mp h
  cases p : r.dir r.len with
  | true =>
    exact by_leaf d1 g v (by simpa [base,p] using a) m (fun s d b f => (ih s d b f).2) p
  | false =>
    have c : r.grade = 2 := by simpa [base,p] using a
    rw [Through,if_neg (by rw [p]; decide)]
    exact (d1.active g (g.active v c)).endOk h p

theorem LinearRays.openings (r : Road) (f : r.LinearRays) (g : r.Good) : r.Exteriors ∧ r.OuterLeaf := by
  generalize eq : r.len = n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have h : r.ShortChains := fun s l b t => ih s.len (by omega) s t b rfl
    exact ⟨on_peaks f g h,on_pole f g h⟩


theorem LinearRays.opening (f : r.LinearRays) (g : r.Good)
    (a : r.root 0) (b : r.leaf r.len) (p : r.dir r.len=true) : r.Opening :=
  toOpen.mpr ((LinearRays.openings r f g).2 a b p)

#print axioms LinearRays.opening
end Morgan.Bank.Road
