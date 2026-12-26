import ReduceTwig

/-! A path between steps on the same page has an even number of
walls. The other page pairs them all. The original page pairs the
interior walls and leaves the two terminal walls. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y z w : Nat}

def stretch (f : Nat → Int) (x y : Nat) := total f (y+1)-total f (x+1)

theorem stretch_zero {f : Nat → Int} (l : x<y) (b : x%2=y%2)
    (step : ∀ k, x<k → k<y → k%2=p%2 → f k + f (k+1)=0) :
    stretch f x y = if x%2=p%2 then f (x+1)+f y else 0 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : y=x+2
    · subst y
      unfold stretch
      rw [total_step _ (x+2),total_step _ (x+1)]
      split
      · omega
      have v : f (x+1)+f (x+2)=0 := step (x+1) (by omega) (by omega) (by omega)
      omega
    have g := ih (y-2) (by omega) (by omega) (by omega)
      (fun k u h => step k u (by omega))
    have t := total_step f (y-1)
    have v := total_step f y
    rw [Nat.sub_add_cancel (show 1≤y by omega)] at t
    unfold stretch at g ⊢
    rw [show y-2+1=y-1 by omega] at g
    by_cases q : x%2=p%2
    · rw [if_pos q] at g ⊢
      have w := step (y-2) (by omega) (by omega) (by omega)
      rw [show y-2+1=y-1 by omega] at w
      have s := total_step f (y-2)
      rw [show y-2+1=y-1 by omega] at s
      omega
    rw [if_neg q] at g ⊢
    have w := step (y-1) (by omega) (by omega) (by omega)
    rw [Nat.sub_add_cancel (show 1≤y by omega)] at w
    omega

def track (r : Road) (x y z : Nat) :=
  stretch (r.rowTerm false (r.wall z false)) x y

def shiftTerm (r : Road) (z w j : Nat) :=
  r.rowTerm false (r.wall z false) j - r.rowTerm false (r.wall w false) j

theorem track_step (r : Road) (x y z w : Nat) :
    r.track x y z - r.track x y w = stretch (r.shiftTerm z w) x y := by
  unfold track stretch shiftTerm
  rw [total_difference,total_difference]
  omega

theorem Good.shift_pair (g : r.Good) (m : j<r.len) (l : z≤r.len) (u : w≤r.len)
    (a1 : j≠z) (a2 : j≠w) (b1 : j+1≠z) (b2 : j+1≠w)
    (e : Apart (r.wall j false) (r.wall (j+1) false) (r.wall z false) (r.wall w false)) :
    r.shiftTerm z w j + r.shiftTerm z w (j+1)=0 := by
  have t := parallel e (g.ne (by omega) l (.inl a1)) (g.ne (by omega) u (.inl a2))
    (g.ne m l (.inl b1)) (g.ne m u (.inl b2))
  have f := congrArg (fun x => r.chart.side j * x) t
  simp only [Int.mul_sub] at f
  unfold shiftTerm rowTerm
  rw [g.side_drop m,Int.neg_mul,Int.neg_mul]
  omega

theorem Good.shift_outer (g : r.Good) (l : x≤r.len) (m : y≤r.len)
    (u : z≤r.len) (v : w≤r.len) (d : z≠x) (d' : z≠y)
    (q : w≠x) (q' : w≠y) (b : r.chart.side x = -r.chart.side y)
    (e : Apart (r.wall z false) (r.wall w false) (r.wall x false) (r.wall y false)) :
    r.shiftTerm z w x + r.shiftTerm z w y=0 := by
  have t := swap e (g.ne u l (.inl d)) (g.ne u m (.inl d'))
    (g.ne v l (.inl q)) (g.ne v m (.inl q'))
  have f := parallel t (g.ne l u (.inl (Ne.symm d))) (g.ne l v (.inl (Ne.symm q)))
    (g.ne m u (.inl (Ne.symm d'))) (g.ne m v (.inl (Ne.symm q')))
  have h := congrArg (fun i => r.chart.side y * i) f
  simp only [Int.mul_sub] at h
  unfold shiftTerm rowTerm
  rw [b,Int.neg_mul,Int.neg_mul]
  omega


end Morgan.Bank.Road


/-! Follow one row along two disjoint visits. A signed count is
constant along the second path. Evaluating at its two terminals
proves that the two pairs of ranks cannot alternate. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p v x y w u : Nat}

structure Visit (r : Road) (p i j : Nat) : Prop where
  lt : i<j
  last : j<r.len
  firstHit : r.touch p i
  lastHit : r.touch p j
  gap : ∀ k, i<k → k<j → ¬r.touch p k

theorem touch.page (d : r.touch p i) : p%2=i%2 := by
  rcases d with rfl|d
  · rfl
  exact d.1

theorem Visit.page (t : r.Visit p i j) : i%2=j%2 :=
  t.firstHit.page.symm.trans t.lastHit.page

theorem Visit.face (t : r.Visit p i j) (f : r.Twig p) (g : r.Good)
    (l : i<k) (u : k<j) (q : i%2=k%2) (a : x<r.len) (d : r.touch p x)
    (z : limb x y) :
    Apart (r.wall k false) (r.wall (k+1) false) (r.wall p false) (r.wall y false) := by
  have w := t.gap k l u
  have s := g.faceTogether (a:=false) (b:=false) f.within a (Nat.lt_trans u t.last)
    f.pulse (t.firstHit.page.trans q)
    ⟨fun b => w (.inl b.symm),fun h => w (.inr h)⟩ d
  rcases z with rfl|rfl
  · exact s.1
  exact s.2

theorem Visit.color (t : r.Visit p i j) (g : r.Good) :
    r.chart.side (i+1) = -r.chart.side j := by
  have a := t.lt
  have b := t.last
  have q := t.page
  rw [g.side_drop (by omega),g.legal.color (show i<r.chart.s.n from Nat.lt_succ_of_lt (by omega)),
    g.legal.color (show j<r.chart.s.n from Nat.lt_succ_of_lt b),q]

theorem Visit.fixed (t : r.Visit p i j) (h : r.Visit p x y)
    (s : j<x ∨ y<i) (f : r.Twig p) (g : r.Good) (l : x<k) (u : k<y) :
    r.track i j k = r.track i j (k+1) := by
  have m := t.lt
  have a := t.last
  have b := h.last
  suffices r.track i j k - r.track i j (k+1) = 0 by omega
  rw [track_step,stretch_zero (p:=k) t.lt t.page]
  · split
    next q =>
      have c := t.firstHit.page.symm.trans h.firstHit.page
      have v1 := h.face f g l u (by omega) (by omega) t.firstHit (.inr rfl)
      have v2 := h.face f g l u (by omega) a t.lastHit (.inl rfl)
      exact g.shift_outer (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (t.color g) (v1.symm.trans v2)
    rfl
  intro z a1 b1 q
  apply g.shift_pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact g.along (by omega) (by omega) q (.inl (by omega))

theorem Visit.balance (t : r.Visit p i j) (h : r.Visit p x y)
    (s : j<x ∨ y<i) (f : r.Twig p) (g : r.Good) :
    r.track i j (x+1) = r.track i j y := by
  suffices ∀ k, x<k → k≤y → r.track i j (x+1) = r.track i j k from
    this _ h.lt (Nat.le_refl _)
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro l u
    by_cases d : x=k
    · subst k;rfl
    exact (ih (by omega) (by omega)).trans (t.fixed h s f g (by omega) u)


end Morgan.Bank.Road


/-! Disjoint successive passages through the same two arms induce
nonalternating pairs in the order of wall ranks. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y w u : Nat}

theorem track_reverse {v z d e : Nat}
    (_ : v≠d) (_ : v≠e) (_ : z≠d) (_ : z≠e)
    (w : bit v d - bit z d = bit v e - bit z e) :
    Apart v z d e := by
  unfold bit at w
  unfold Apart inside
  split at w <;> split at w <;> split at w <;> split at w <;> omega

theorem Good.shift_return (g : r.Good) (l : x≤r.len) (m : y≤r.len)
    (u : z≤r.len) (v : w≤r.len) (d : x≠z) (d' : x≠w)
    (q : y≠z) (q' : y≠w) (b : r.chart.side x = -r.chart.side y)
    (e : r.shiftTerm z w x + r.shiftTerm z w y=0) :
    Apart (r.wall x false) (r.wall y false) (r.wall z false) (r.wall w false) := by
  apply track_reverse
  · exact g.ne l u (.inl d)
  · exact g.ne l v (.inl d')
  · exact g.ne m u (.inl q)
  · exact g.ne m v (.inl q')
  unfold shiftTerm rowTerm at e
  rw [b,Int.neg_mul,Int.neg_mul] at e
  rw [show r.chart.side y = (if r.dir y=r.face y then (1:Int) else -1) from rfl] at e
  split at e <;> simp at e <;> omega

theorem Visit.planar (t : r.Visit p i j) (h : r.Visit p x y)
    (s : j<x ∨ y<i) (f : r.Twig p) (g : r.Good) :
    Apart (r.wall (i+1) false) (r.wall j false) (r.wall (x+1) false) (r.wall y false) := by
  have m := t.lt
  have b := h.lt
  have l := t.last
  have v := h.last
  have q := t.balance h s f g
  have q1 : r.track i j (x+1) - r.track i j y = 0 := by omega
  rw [track_step,stretch_zero (p:=i) t.lt t.page,if_pos rfl] at q1
  · exact g.shift_return (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (t.color g) q1
  intro k c a1 e
  apply g.shift_pair (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have z1 := t.face f g c a1 e.symm (by omega) h.firstHit (.inr rfl)
  have z2 := t.face f g c a1 e.symm v h.lastHit (.inl rfl)
  exact z1.symm.trans z2

#print axioms Visit.planar


end Morgan.Bank.Road
