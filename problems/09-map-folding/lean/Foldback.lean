import ChainOpen
import TwinSplit

/-! The turn at the end of a doubled path creates two nested copies
of each ray. Both copies of distinct rays inherit all old splits. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p : Nat}

def origin (r : Road) (i : Nat) := if i<r.len then i else r.last-(i+1)

theorem source_step (h : r.doubled.Branch i) :
    r.Branch (r.origin i) ∧ (r.origin i)%2=i%2 ∧
    ((i<r.len ∧ r.ix i=r.origin i ∧ r.ix (i+1)=r.origin i+1 ∧
      r.doubled.dir i=r.dir (r.origin i)) ∨
    (r.len<i ∧ r.ix i=r.origin i+1 ∧ r.ix (i+1)=r.origin i ∧
      r.doubled.dir i=(!r.dir (r.origin i)))) := by
  have l : i < r.last := h.within
  have d := h.pulse
  unfold straight doubled at d
  unfold last at l
  by_cases a : i<r.len
  · have s : i+1≤r.len := a
    simp only [if_pos (Nat.le_of_lt a),if_pos s] at d
    have v : r.origin i=i := if_pos a
    rw [v]
    exact ⟨⟨a,d⟩,rfl,.inl ⟨a,if_pos (Nat.le_of_lt a),if_pos s,if_pos (Nat.le_of_lt a)⟩⟩
  by_cases b : i=r.len
  · subst i
    simp only [if_pos (Nat.le_refl _),if_neg (Nat.not_succ_le_self _),
      show r.last-(r.len+1)=r.len by unfold last;omega] at d
    cases e : r.dir r.len <;> simp [e] at d
  have t : r.last-(i+1)+1=r.last-i := by unfold last;omega
  have u : ¬i≤r.len := by omega
  have v : ¬i+1≤r.len := by omega
  simp only [if_neg u,if_neg v] at d
  have y : r.origin i=r.last-(i+1) := if_neg a
  rw [y]
  have e := Bool.not_inj d
  rw [← t] at e
  refine ⟨⟨by unfold last;omega,e.symm⟩,by unfold last;omega,
    .inr ⟨by omega,(if_neg u).trans t.symm,if_neg v,?_⟩⟩
  change (if i≤r.len then r.dir i else !r.dir (r.last-i))=_
  rw [if_neg u,← t,e]

theorem doubles_inside (h : r.contains (r.ix i) (r.ix j)) :
    r.doubled.contains i j := by
  have := coordinate r i
  have := coordinate r j
  unfold contains at *
  omega

theorem different_sources (g : r.Good) (x : r.doubled.Branch i)
    (y : r.doubled.Branch j) (u : i%2=j%2) (n : r.origin i≠r.origin j) :
    r.doubled.transit i j ↔ r.transit (r.origin i) (r.origin j) := by
  obtain ⟨_,a,c⟩ := source_step x
  obtain ⟨_,b,d⟩ := source_step y
  have z : (r.origin i)%2=(r.origin j)%2 := a.trans (u.trans b.symm)
  have f {i j : Nat} (l : r.ix i≠r.ix j) :
      r.doubled.contains i j ↔ r.contains (r.ix i) (r.ix j) :=
    ⟨fun h => g.projects h l,doubles_inside⟩
  have k : r.ix i≠r.ix j ∧ r.ix i≠r.ix (j+1) ∧ r.ix (i+1)≠r.ix j ∧
      r.ix (i+1)≠r.ix (j+1) := by
    rcases c with c|c <;> rcases d with d|d <;> omega
  simp only [transit,spans,u,z,true_and,f k.1,f k.2.1,f k.2.2.1,f k.2.2.2]
  rcases c with ⟨_,x1,x2,_⟩|⟨_,x1,x2,_⟩ <;>
    rcases d with ⟨_,y1,y2,_⟩|⟨_,y1,y2,_⟩ <;>
    simp only [x1,x2,y1,y2] <;> simp only [and_comm,or_comm]

theorem same_sources (g : r.Good) (x : r.doubled.Branch i)
    (y : r.doubled.Branch j) (u : i%2=j%2) (n : r.origin i=r.origin j) :
    i=j ∨ r.doubled.transit i j ∨ r.doubled.transit j i := by
  by_cases e : i=j
  · exact .inl e
  have b : i<r.last := x.within
  have c : j<r.last := y.within
  obtain ⟨h,_,v⟩ := source_step x
  obtain ⟨_,_,w⟩ := source_step y
  have z : r.ix i=r.ix (j+1) ∧ r.ix (i+1)=r.ix j ∧
      r.doubled.dir i=(!r.doubled.dir j) := by
    have op : (i<r.len ∧ r.len<j) ∨ (j<r.len ∧ r.len<i) := by
      unfold origin last at n
      unfold last at b c
      rcases v with v|v <;> rcases w with w|w <;> split at n <;> split at n <;> omega
    rcases v with ⟨a,l,m,t⟩|⟨a,l,m,t⟩ <;> rcases w with ⟨f,o,p,q⟩|⟨f,o,p,q⟩ <;>
      first | (exfalso;omega) | simp [l,m,t,o,p,q,n]
  cases h : r.doubled.dir i with
  | true =>
    exact .inr (.inr ⟨u.symm,.inr ⟨g.inner b (by omega) (by omega) z.2.1 (x.pulse.symm.trans h),
      g.inner (by omega) c (by omega) z.1 h⟩⟩)
  | false =>
    have d : r.doubled.dir j=true := by
      rw [z.2.2] at h
      simpa using h
    exact .inr (.inl ⟨u,.inr ⟨g.inner c (by omega) (by omega) z.1.symm (y.pulse.symm.trans d),
      g.inner (by omega) b (by omega) z.2.1.symm d⟩⟩)

theorem LinearRays.double (f : r.LinearRays) (g : r.Good) : r.doubled.LinearRays := by
  intro p i j h l m a b
  have x : r.doubled.Branch i := ⟨l,g.double.child h.within l h.pulse a.2⟩
  have y : r.doubled.Branch j := ⟨m,g.double.child h.within m h.pulse b.2⟩
  have u := a.1.symm.trans b.1
  by_cases n : r.origin i=r.origin j
  · exact same_sources g x y u n
  have d := (different_sources g x y u n).mpr
  have e := (different_sources g y x u.symm (Ne.symm n)).mpr
  by_cases v : r.origin p=r.origin i
  · rw [← v] at d
    exact .inr (.inl (d ((different_sources g h y b.1 (by rwa [v])).mp b)))
  have q := (different_sources g h x a.1 v).mp a
  by_cases w : r.origin p=r.origin j
  · rw [← w] at e
    exact .inr (.inr (e q))
  have t := (different_sources g h y b.1 w).mp b
  rcases f _ _ _ (source_step h).1 (source_step x).1.within (source_step y).1.within q t with
    k|k|k
  · exact False.elim (n k)
  · exact .inr (.inl (d k))
  exact .inr (.inr (e k))

#print axioms LinearRays.double
end Morgan.Bank.Road
