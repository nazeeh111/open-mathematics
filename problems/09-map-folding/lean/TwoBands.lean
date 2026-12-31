import BranchEvent
import SeparatingCuts

/-! For a cut into two bands, a crossing is a gate on both sides.
There is no branch below an exterior gate. The two sides give the
same order, including the same immediate children, at crossings. -/
namespace Ribbon

noncomputable section
open Classical Zone
namespace Cut

structure Two where
  n : Nat
  w : Order
  part : Bool → SetN
  ok : Legal n w
  band : ∀ b, Band n w (part b)
  apart : ∀ i, i≤n → ∀ b, part b i → ¬part (!b) i
  sep : ∀ i j, i≤n → j≤n → ∀ b, part b i → part (!b) j → Ribbon.sep w i j

namespace Two
def zone (t : Two) (b : Bool) : Zone := ⟨t.n,t.w,t.part b,t.ok,t.band b⟩
def cross (t : Two) (i : Nat) := (t.zone false).gate i ∧ (t.zone true).gate i
def clearOutside (t : Two) :=
  ∀ b x y, (t.zone b).gate x → ¬t.cross x → (t.zone b).weak x y → ¬(t.zone b).branch y

variable {t : Two} {b : Bool} {i j k x y : Nat}

theorem gate (e : t.cross i) (b : Bool) : (t.zone b).gate i := by
  cases b
  · exact e.1
  exact e.2
theorem lt (e : t.cross i) : i<t.n := e.1.lt

theorem inn (e : t.cross i) (b : Bool) : t.part (!b) ((t.zone b).out i) := by
  have w := (gate e b).inn
  have x := (gate e (!b)).change
  have l := lt e
  change ¬(t.part (!b) i ↔ t.part (!b) (i+1)) at x
  change t.part b (home (t.part b) i) at w
  change t.part (!b) (away (t.part b) i)
  unfold home at w;unfold away
  split at w <;> rename_i d
  · rw [if_pos d]
    exact Classical.byContradiction fun y => x (iff_of_false (t.apart _ (by omega) b w) y)
  rw [if_neg d]
  exact Classical.byContradiction fun y => x (iff_of_false y (t.apart _ l b w))

theorem paired (g : (t.zone b).gate i) (f : t.part (!b) ((t.zone b).out i)) : t.cross i := by
  have l : (t.zone (!b)).gate i := by
    have d := t.apart _ g.edge.left b g.inn
    have h := (g.edge.rev.gate (B:=t.part (!b)) f d).1
    rw [edge, Nat.min_comm,show min (home (t.zone b).B i) (away (t.zone b).B i)=i from g.idx] at h
    exact h
  cases b
  · exact ⟨g,l⟩
  exact ⟨l,g⟩

theorem arms (e : t.cross i) (b : Bool) : Ribbon.sep t.w ((t.zone b).h i) ((t.zone b).out i) :=
  t.sep _ _ (gate e b).edge.left (gate e b).edge.right b (gate e b).inn (inn e b)

theorem ray (e : t.cross i) : Ribbon.ray t.w i := by
  have u := e.1.edge.ray.mpr (arms e false)
  rw [e.1.idx] at u
  exact u

theorem desc (e : t.cross i) (d : (t.zone b).above i j) :
    t.cross j ∧ split t.w i j := by
  have a := (gate e b).edge
  have f := d.bot.edge
  rw [d.page] at a
  have n : ¬encl t.w ((t.zone b).h i) ((t.zone b).out j) :=
    fun g => d.bot.out ((t.band b).down a.left f.right d.top.inn g)
  have z := t.ok.mate_ray a f (arms e b) d.ins n
  have c := paired d.bot ((t.band (!b)).down a.right f.right (inn e b) z)
  have w := (a.split_iff f).mpr (Or.inl ⟨d.ins,z⟩)
  rw [d.top.idx,d.bot.idx] at w
  exact ⟨c,w⟩

theorem up (e : t.cross i) (u : j<t.n) (d : split t.w i j) (b : Bool) :
    (t.zone b).above i j := by
  have g := gate e b
  have a := g.edge
  have f := forward u
  rw [d.1] at a
  have l := a.split_iff (w:=t.w) f
  rw [g.idx,show edge j (j+1)=j by unfold edge;omega] at l
  have build {x y : Nat} (e' : Edge t.n (j%2) x y) (p : edge x y=j)
      (m : encl t.w ((t.zone b).h i) x) (r : encl t.w ((t.zone b).out i) y) :
      (t.zone b).above i j := by
    have s := (t.band b).down a.left e'.left g.inn m
    have v := (t.band (!b)).down a.right e'.right (inn e b) r
    have h := e'.gate s (fun z => t.apart _ e'.right b z v)
    rw [p] at h
    refine ⟨g,h.1,d.1,?_⟩
    change encl t.w _ (home (t.part b) j)
    rwa [h.2.1]
  rcases l.mp d with ⟨m,r⟩|⟨m,r⟩
  · exact build f (by unfold edge;omega) m r
  exact build f.rev (by unfold edge;omega) m r

theorem lower (e : t.cross i) (d : (t.zone b).above i j) (b' : Bool) :
    (t.zone b').above i j :=
  up e d.bot.lt (desc e d).2 b'

theorem child_on (e : t.cross i) (d : (t.zone b).child i j) (b' : Bool) :
    (t.zone b').child i j := by
  have a := d.edge (gate e b)
  have u := lower e a b'
  obtain ⟨l,h⟩ := parentSpec u
  refine ⟨l.bot,?_⟩
  rcases h with h|h
  · exact h.symm
  have k := lower e h b
  have z := lower (desc e h).1 l b
  have c := d.upper z
  rcases c with c|c
  · exact c
  exact False.elim (k.rev c)

theorem branching (e : t.cross i) (a : (t.zone b).branch i) (b' : Bool) :
    (t.zone b').branch i := by
  obtain ⟨x,y,u,w,l⟩ := a
  exact ⟨x,y,child_on e u b',child_on e w b',l⟩

def H (t : Two) (i : Nat) := t.cross i ∧ (t.zone false).branch i
def labels (t : Two) (b : Bool) := (t.zone b).label
def D (t : Two) (x i : Nat) := flag (t.cross x ∧ (t.zone false).weak x i)
abbrev possible (t : Two) := Potential t.H t.labels blank

theorem weak_value (a : t.clearOutside) (e : (t.zone b).gate x) (h : t.H i) :
    t.D x i = flag ((t.zone b).weak x i) := by
  rw [D,eqflag]
  constructor
  · rintro ⟨u,g|g⟩
    · exact .inl g
    exact .inr (lower u g b)
  intro d
  have u : t.cross x := Classical.byContradiction
    (fun q => a _ _ _ e q d (branching h.1 h.2 b))
  refine ⟨u,?_⟩
  rcases d with d|d
  · exact .inl d
  exact .inr (lower u d false)

theorem from_visit (a : t.clearOutside) (e : (t.zone b).visit x y) :
    t.possible (fun i => t.D x i ^^ t.D y i) := by
  let g : Bool → Label → Bool := fun k f => if k=b then f x y else false
  refine ⟨g,by intro k;unfold g;split <;> rfl,?_⟩
  intro i hi
  have d : delta t.labels g i = (t.zone b).label i x y := by
    cases b <;> simp [delta,g,labels]
  change delta t.labels g i=(t.D x i ^^ t.D y i)
  rw [d,label_read e,weak_value a e.left hi,weak_value a e.right hi]
  rfl

end Two
end Cut
end

end Ribbon
