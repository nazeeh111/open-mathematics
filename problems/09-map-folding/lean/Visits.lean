import GateObserve
import ParitySum

/-! The gates of a band and the two ends of a paired visit. A band
contains whole columns and no outside wall lies between two band walls. -/
namespace Ribbon

noncomputable section
open Classical

abbrev SetN := Nat → Prop
structure Band (n : Nat) (w : Order) (B : SetN) : Prop where
  outside : ∀ {i j k}, i≤n → j≤n → k≤n → B i → B j → ¬ B k →
    ∀ s t u, ¬ mid (w i s) (w j t) (w k u)

structure Gate (n : Nat) (B : SetN) (i : Nat) : Prop where
  lt : i<n
  change : ¬ (B i ↔ B (i+1))

def home (B : SetN) (i : Nat) := if B i then i else i+1
def away (B : SetN) (i : Nat) := if B i then i+1 else i

structure Visit (n : Nat) (B : SetN) (i j : Nat) : Prop where
  lt : i<j
  top : j<n
  first : ¬ B i
  last : ¬ B (j+1)
  inner : ∀ k, i<k → k≤j → B k

def Pair (n : Nat) (B : SetN) (i j : Nat) := Visit n B i j ∨ Visit n B j i

variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN}

theorem Gate.edge (g : Gate n B i) : Edge n (i%2) (home B i) (Ribbon.away B i) := by
  unfold home Ribbon.away
  split
  · exact forward g.lt
  exact (forward g.lt).rev

theorem Gate.idx (_g : Gate n B i) : Ribbon.edge (home B i) (Ribbon.away B i)=i := by
  unfold home Ribbon.away Ribbon.edge
  split <;> omega

theorem Gate.inn (e : Gate n B i) : B (home B i) := by
  unfold home
  split
  · assumption
  next h =>
    apply Classical.byContradiction
    intro u
    exact e.change (iff_of_false h u)

theorem Gate.out (e : Gate n B i) : ¬B (Ribbon.away B i) := by
  unfold away
  split
  next h => exact fun t => e.change (iff_of_true h t)
  assumption

theorem Edge.gate (e : Edge n p i j) (a : B i) (b : ¬B j) :
    Gate n B (edge i j) ∧ home B (edge i j)=i ∧ Ribbon.away B (edge i j)=j := by
  refine ⟨⟨e.le,?_⟩,?_⟩
  · rcases e.either with ⟨x,y⟩|⟨x,y⟩ <;> rw [← y,← x] <;> simp [a,b]
  unfold home Ribbon.away
  rcases e.either with ⟨x,y⟩|⟨x,y⟩ <;> rw [← y,← x] <;> simp [a,b]

theorem Visit.left (q : Visit n B i j) : Gate n B i :=
  ⟨Nat.lt_trans q.lt q.top,fun u => q.first (u.mpr (q.inner _ (by omega) q.lt))⟩
theorem Visit.right (q : Visit n B i j) : Gate n B j :=
  ⟨q.top,fun u => q.last (u.mp (q.inner _ q.lt (Nat.le_refl _)))⟩
theorem Visit.start (q : Visit n B i j) : home B i=i+1 := if_neg q.first
theorem Visit.finish (q : Visit n B i j) : home B j=j := if_pos (q.inner _ q.lt (Nat.le_refl _))
theorem Visit.full (q : Visit n B i j) (x : i<k) (y : k<j) : ¬Gate n B k :=
  fun a => a.change (iff_of_true (q.inner _ x (by omega)) (q.inner _ (by omega) y))

theorem Visit.unique (e : Visit n B i j) (f : Visit n B i k) : j=k := by
  have := e.lt;have := f.lt
  by_cases d : j<k
  · exact False.elim (e.last (f.inner _ (by omega) d))
  by_cases a : k<j
  · exact False.elim (f.last (e.inner _ (by omega) a))
  omega
theorem Visit.unique' (e : Visit n B j i) (f : Visit n B k i) : j=k := by
  have := e.lt;have := f.lt
  by_cases d : j<k
  · exact False.elim (f.first (e.inner _ d (by omega)))
  by_cases a : k<j
  · exact False.elim (e.first (f.inner _ a (by omega)))
  omega
theorem Visit.no (e : Visit n B i j) (f : Visit n B j k) : False :=
  f.first (e.inner _ e.lt (Nat.le_refl _))
theorem Visit.apart (e : Visit n B i j) (f : Visit n B k l) (d : i≠k) :
    j<k ∨ l<i := by
  by_cases t : i<k
  · exact .inl (Nat.lt_of_not_ge (fun z => f.first (e.inner _ t z)))
  exact .inr (Nat.lt_of_not_ge (fun z => e.first (f.inner _ (by omega) z)))
theorem Pair.rev (e : Pair n B i j) : Pair n B j i := e.symm
theorem Pair.ne (e : Pair n B i j) : i≠j := by
  rcases e with e|e <;> have := e.lt <;> omega
theorem Pair.unique (e : Pair n B i j) (f : Pair n B i k) : j=k := by
  rcases e with e|e <;> rcases f with f|f
  · exact e.unique f
  · exact False.elim (f.no e)
  · exact False.elim (e.no f)
  exact e.unique' f
theorem Pair.gate (e : Pair n B i j) : Gate n B i :=
  e.elim Visit.left Visit.right

theorem Band.below (b : Band n w B) (h : Legal n w) (u : i≤n) (v : j≤n) (l : k≤n)
    (a : B i) (c : B j) (d : ¬B k) (s t r : Bool) :
    (w i s < w k r ↔ w j t < w k r) := by
  have e := b.outside u v l a c d s t r
  have x := h.ne (s:=s) (t:=r) u l (.inl (fun z => d (z ▸ a)))
  have y := h.ne (s:=t) (t:=r) v l (.inl (fun z => d (z ▸ c)))
  unfold mid at e
  omega

theorem Band.down (b : Band n w B) (u : i≤n) (v : j≤n) (a : B i) (c : encl w i j) :
    B j := by
  apply Classical.byContradiction
  intro d
  have x := b.outside u u v a a d false true false
  apply x
  rw [mid.bounds]
  have := wall_bounds w j false
  exact ⟨Nat.lt_of_lt_of_le c.1 this.1,Nat.lt_of_le_of_lt this.2 c.2⟩

theorem Band.whole (b : Band n w B) (u : i≤n) (v : j≤n) (k0 : k≤n)
    (a : B i) (c : B j) (d : Ribbon.below w i k) (e : Ribbon.below w k j) : B k := by
  apply Classical.byContradiction
  intro f
  have := wall_bounds w i false
  have := wall_bounds w j false
  have := wall_bounds w k false
  unfold Ribbon.below at d e
  exact b.outside u v k0 a c f false false false (.inl ⟨by omega,by omega⟩)

end

end Ribbon
