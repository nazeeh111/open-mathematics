import ChainPairs

/-! A split pair in an interval is also a split pair in the full path.
Reversal renames the pages uniformly. This makes the reduction to
indecomposable active paths valid in the smaller class. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p : Nat}

theorem LinearRays.front (f : r.LinearRays) (l : k≤r.len) : (r.front k).LinearRays := by
  intro p i j h b d
  exact f p i j ⟨Nat.lt_of_lt_of_le h.within l,h.pulse⟩
    (Nat.lt_of_lt_of_le b l) (Nat.lt_of_lt_of_le d l)

theorem transit_rest (r : Road) (k i j : Nat) :
    (r.rest k).transit i j ↔ r.transit (k+i) (k+j) := by
  have t : i%2=j%2 ↔ (k+i)%2=(k+j)%2 := by omega
  rw [transit,transit,t]
  rfl

theorem LinearRays.rest (f : r.LinearRays) (k : Nat) : (r.rest k).LinearRays := by
  intro p i j h l m a b
  have t : p<r.len-k := h.within
  change i<r.len-k at l
  change j<r.len-k at m
  rw [transit_rest] at a b
  rw [transit_rest,transit_rest]
  exact (f _ _ _ ⟨by omega,h.pulse⟩ (by omega) (by omega) a b).imp_left (by omega)

theorem transit_retreat (r : Road) (k : Nat) (l : i<r.len-k) (m : j<r.len-k) :
    (r.retreat k).transit i j ↔ r.transit (r.bar i) (r.bar j) := by
  have a : r.bar i<r.len := by unfold bar;omega
  have b : r.bar j<r.len := by unfold bar;omega
  have h := reverse_transit a b
  rw [show r.bar (r.bar i)=i by unfold bar;omega,
    show r.bar (r.bar j)=j by unfold bar;omega] at h
  exact h

theorem LinearRays.retreat (f : r.LinearRays) (k : Nat) : (r.retreat k).LinearRays := by
  intro p i j h l m a b
  have t : p<r.len-k := h.within
  change i<r.len-k at l
  change j<r.len-k at m
  have q : r.straight (r.bar p) := by
    have u := h.pulse
    change r.dir (r.len-p) = r.dir (r.len-(p+1)) at u
    rw [straight,bar,show r.len-(p+1)+1=r.len-p by omega]
    exact u.symm
  rw [transit_retreat r k t l] at a
  rw [transit_retreat r k t m] at b
  rw [transit_retreat r k l m,transit_retreat r k m l]
  exact (f _ _ _ ⟨by unfold bar;omega,q⟩ (by unfold bar;omega) (by unfold bar;omega) a b).imp_left
    (by unfold bar;omega)

private theorem trimBack (f : r.LinearRays) (h : ¬r.straight (r.len-1)) (l : 0<r.len)
    (s : ∀ u : Road, u.len < r.len → u.LinearRays → u.Good → u.Active → u.Paper) (g : r.Good) (a : r.Active) : r.Paper := by
  let i := r.len-1
  have u : i < r.len := by unfold i;omega
  have b := s _ u (f.front (by omega)) (g.front (Nat.le_of_lt u))
    ((final_cut h l g).front (Nat.le_of_lt u) a)
  obtain ⟨x,e,w⟩ := b
  refine ⟨x,e,?_⟩
  have z : r.word=(r.front i).word++[r.read i (i+1)] := by
    have t := r.letters_split 0 i 1
    rw [show i+1=r.len by unfold i; omega] at t
    rw [word,t,Nat.zero_add,letters,letters,word,front_letters];rfl
  rw [z,marks_app,marks,if_neg (mt (is_pulse r i).mp h),marks,List.append_nil]
  exact w

private theorem trimFront (f : r.LinearRays) (h : ¬r.straight 0) (l : 0<r.len)
    (p : r.straight (r.len-1)) (s : ∀ u : Road, u.len < r.len → u.LinearRays → u.Good → u.Active → u.Paper)
    (g : r.Good) (a : r.Active) : r.Paper := by
  obtain ⟨k,u,d,v⟩ : ∃ k, 0<k ∧ k<r.len ∧ r.straight k ∧
      ∀ j, j<k → ¬r.straight j := by
    suffices ∀ i, i<r.len → r.straight i →
        ∃ k, 0<k ∧ k<r.len ∧ r.straight k ∧ ∀ j, j<k → ¬r.straight j from
      this _ (by omega) p
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro m t
      by_cases f : ∃ j, j<i ∧ r.straight j
      · obtain ⟨j,y,z⟩ := f
        exact ih _ y (by omega) z
      have w : i≠0 := by intro e;subst i;contradiction
      exact ⟨i,by omega,m,t,fun j x y => f ⟨j,x,y⟩⟩
  obtain ⟨b,fst⟩ := v
  have cut : r.ClearCut k := by
    constructor
    · exact fun j y z => (fst _ y z).elim
    exact fun _ _ m t => no_contribution
      (fun i l w => fst _ l (g.child m (by omega) t w.2))
  have n := Nat.le_of_lt d
  exact cut.assemble d b a (s _ d (f.front (by omega)) (g.front n) (cut.front n a))
    (s _ (show r.len-k<r.len by omega) (f.rest _) (g.rest n) (cut.rest n a (cut.at_base d b a)))

theorem LinearRays.active (f : r.LinearRays) (g : r.Good) (a : r.Active) : r.Paper := by
  generalize eq : r.len=n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have s : ∀ u : Road, u.len < r.len → u.LinearRays → u.Good → u.Active → u.Paper := fun d v e h y => ih d.len (by omega) e h y rfl
    by_cases q : ∃ i, i<r.len ∧ r.straight i ∧ r.level i≠1
    · have l : 0<r.len := by obtain ⟨i,x,_⟩ := q; omega
      by_cases y : r.straight (r.len-1)
      · by_cases t : r.straight 0
        · apply Classical.byContradiction
          intro no
          apply no
          have b : 1<r.len := by
            obtain ⟨i,d,p,n⟩ := q
            apply Classical.byContradiction
            intro z
            exact n (a.no_descendants d p
              (fun k u h => no_self r i ((show k=i by omega) ▸ h))).2
          refine f.core ⟨g,a,t,⟨l,y⟩,b,?_⟩
          · intro k e d p z
            have u := Nat.le_of_lt d
            exact no (z.assemble d p a (s _ d (f.front (by omega)) (g.front u) (z.front u a))
              (s _ (show r.len-k<r.len by omega) (f.rest _) (g.rest u) (z.rest u a (z.at_base d p a))))
        exact trimFront f t l y s g a
      exact trimBack f y l s g a
    exact ground_paper (fun i l p => Classical.byContradiction (fun z => q ⟨i,l,p,z⟩))

#print axioms LinearRays.active
end Morgan.Bank.Road
