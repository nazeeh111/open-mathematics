import CleanCuts
import GateObserve

/-! Equivalence with the three-row paper's sheet and rank predicates.
The index of the first column is zero. A path of length n has n+1 columns. -/
namespace Ribbon
open Morgan.Bank ThreeRows.Rectangles

def fromRanks (w : Layers) : Order := fun i s => w ⟨row s,i⟩
def toRanks (w : Order) : Layers := fun p => w p.col (decide (p.row≠0))

variable {n i j p : Nat} {m : Sheet} {w : Layers} {v : Order}
variable {x y z t : Point}

theorem decoded (i : Nat) (s : Bool) (v : Order) : toRanks v ⟨row s,i⟩=v i s := by
  cases s <;> rfl

theorem unpack (h : Valid m w) (a : m.height=2) (b : m.width=n+1) :
    Legal n (fromRanks w) := by
  have ins (i : Nat) (s : Bool) (l : i≤n) : Inside m ⟨row s,i⟩ :=
    ⟨by rw [a];exact row_lt _,by change i<m.width;rw [b];omega⟩
  have inj {i j : Nat} {s t : Bool} (l : i≤n) (u : j≤n)
      (e : w ⟨row s,i⟩=w ⟨row t,j⟩) : i=j ∧ s=t := by
    obtain ⟨r,z⟩ := Point.mk.inj (h.unique _ _ (ins _ _ l) (ins _ _ u) e)
    exact ⟨z,by revert r;cases s <;> cases t <;> decide⟩
  refine ⟨fun l u e => inj l u e,?_,?_⟩
  · intro i j l u d
    have f (i : Nat) (l : i≤n) := ThreeRows.Rectangles.Edge.down (m:=m)
      (r:=0) (c:=i) (by omega) (by omega)
    have ne (s t : Bool) : w ⟨row s,i⟩ ≠ w ⟨row t,j⟩ :=
      fun z => d (inj l u z).1
    exact apart_of h (f i l) (f j u) (ends_of ..) (ends_of ..)
      (ne false false) (ne false true) (ne true false) (ne true true)
  intro i j s t l u page d
  have r (i : Nat) (s : Bool) (l : i<n) := ThreeRows.Rectangles.Edge.across (m:=m)
    (r:=row s) (c:=i) (by rw [a];exact row_lt s) (by omega)
  have f := r i s l
  rw [page] at f
  have aux (k z : Nat) (c : k≤n) (e : z≤n) (p : k=z → i=j) :
      w ⟨row s,k⟩ ≠ w ⟨row t,z⟩ := by
    intro q
    obtain ⟨t1,t2⟩ := inj c e q
    exact d.elim (· (p t1)) (· t2)
  exact apart_of h f (r j t u) (ends_of ..) (ends_of ..)
    (aux i j (by omega) (by omega) id) (aux i (j+1) (by omega) u (by omega))
    (aux (i+1) j l (by omega) (by omega)) (aux (i+1) (j+1) l u (by omega))

/-- Each reference crease has a concrete type and two unordered endpoints. -/
def ends (x y a b : Point) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
def horizontal (n p : Nat) (x y : Point) :=
  ∃ i s, i<n ∧ p=i%2 ∧ ends x y ⟨row s,i⟩ ⟨row s,i+1⟩
def seamEdge (n p : Nat) (x y : Point) :=
  ∃ i, i≤n ∧ p=2 ∧ ends x y ⟨0,i⟩ ⟨1,i⟩

theorem describe (a : m.height=2) (b : m.width=n+1) (e : ThreeRows.Rectangles.Edge m x y p) :
    horizontal n p x y ∨ seamEdge n p x y := by
  cases e with
  | @down r c h l =>
    have t : r=0 := by omega
    subst r
    exact .inr ⟨c,by omega,rfl,ends_of ..⟩
  | @across r c h l =>
    have t : r=0 ∨ r=1 := by omega
    rcases t with rfl|rfl
    · exact .inl ⟨c,false,by omega,rfl,ends_of ..⟩
    exact .inl ⟨c,true,by omega,rfl,ends_of ..⟩

theorem ends.rise {a b : Point} (e : ends x y a b)
    (h : w x<w y) (u : toRanks v a ≠ toRanks v b)
    (r : toRanks v a<toRanks v b ↔ w a<w b) : toRanks v x<toRanks v y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem ends.apart {a b c d : Point} (e : ends x y a b) (f : ends z t c d)
    (g : free (toRanks v a) (toRanks v b) (toRanks v c) (toRanks v d)) :
    free (toRanks v x) (toRanks v y) (toRanks v z) (toRanks v t) := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  · exact g.rev₂
  · exact g.rev₁
  exact g.rev₁.rev₂

theorem ends.diff {a b c d : Point} (e : ends x y a b) (f : ends z t c d)
    (d1 : x≠z) (d2 : x≠t) (ac : a=c) (bd : b=d) : False := by
  subst c;subst d
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> contradiction

theorem physical_free (g : Legal n v)
    (e : horizontal n p x y ∨ seamEdge n p x y)
    (f : horizontal n p z t ∨ seamEdge n p z t) (d1 : x≠z) (d2 : x≠t) :
    free (toRanks v x) (toRanks v y) (toRanks v z) (toRanks v t) := by
  rcases e with ⟨i,s,l,c,u⟩|⟨i,l,c,u⟩ <;>
    rcases f with ⟨j,r,h,b,d⟩|⟨j,h,b,d⟩
  · apply u.apart d
    rw [decoded,decoded,decoded,decoded]
    apply g.links l h (c.symm.trans b)
    by_cases t : i=j
    · subst j
      exact .inr (fun e => u.diff d d1 d2 (by rw [e]) (by rw [e]))
    exact .inl t
  · omega
  · omega
  apply u.apart d
  exact g.seam (i:=i) (j:=j) l h (fun e => u.diff d d1 d2 (by rw [e]) (by rw [e]))

theorem repack (h : Valid m w) (a : m.height=2) (b : m.width=n+1)
    (g : Legal n v) (u : Same n (fromRanks w) v) : Valid m (toRanks v) := by
  constructor
  · rintro ⟨i,c⟩ ⟨j,d⟩ ⟨l,r⟩ ⟨p,q⟩ s
    change i<m.height at l
    change j<m.height at p
    change c<m.width at r
    change d<m.width at q
    change v c (decide (i≠0))=v d (decide (j≠0)) at s
    obtain ⟨m1,m2⟩ := g.inj (by omega) (by omega) s
    rw [decide_eq_decide] at m2
    have : i=j := by omega
    rw [this,m1]
  · intro x y p e
    have l := h.rises _ _ _ e
    rcases describe a b e with ⟨i,s,d,_,t⟩|⟨i,d,_,t⟩
    · apply t.rise l
      · rw [decoded,decoded]
        exact g.ne (Nat.le_of_lt d) d (.inl (by omega))
      rw [decoded,decoded];exact u.links d s
    exact t.rise l (g.ne (s:=false) (t:=true) d d (.inr (by decide))) (u.seam d)
  intro x y z t p e f r
  have d1 : x≠z := fun l => (Nat.ne_of_lt r.1) (congrArg _ l)
  have d2 : x≠t := fun l => (Nat.ne_of_lt (Nat.lt_trans r.1 (Nat.lt_trans r.2.1 r.2.2))) (congrArg _ l)
  have s := physical_free g (describe a b e) (describe a b f) d1 d2
  have u : mid (toRanks v x) (toRanks v y) (toRanks v z) := .inl ⟨r.1,r.2.1⟩
  have t := s.mp u
  unfold mid at t;omega

#print axioms repack
end Ribbon
