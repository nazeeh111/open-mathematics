import Direct

/-! A discrete surface map. The node type consists of the paper's vertices.
    Its size, boundary, turn word, and joined edges are fixed for all targets.
    Only the two shortest axis edges through the origin are needed below. -/
namespace Nets.Grid
open Rim

structure Pt where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def origin : Pt := ⟨0,0,0⟩
def east (i : Nat) : Pt := ⟨i,0,0⟩
def north (i : Nat) : Pt := ⟨0,i,0⟩

def axis (d x : Nat) : Prop := x=0 ∨ x=d
def corner (b : Box) (p : Pt) :=
  axis b.a p.x ∧ axis b.b p.y ∧ axis b.c p.z

instance (b : Box) (p : Pt) : Decidable (corner b p) := by
  unfold corner axis
  infer_instance

def near (n : Nat) (p q : Pt) : Prop :=
  p.x ≤ q.x+n ∧ q.x ≤ p.x+n ∧ p.y ≤ q.y+n ∧ q.y ≤ p.y+n ∧
  p.z ≤ q.z+n ∧ q.z ≤ p.z+n

theorem near.step {p q r : Pt} {n : Nat}
    (a : near n p q) (b : near 1 q r) : near (n+1) p r := by
  unfold near at *
  omega

theorem axis.near_eq {a x y n : Nat} (h : n<a) (u : axis a x) (v : axis a y)
    (p : x≤y+n) (q : y≤x+n) : x=y := by
  unfold axis at *
  omega

theorem shortest {b : Box} {p q : Pt} {n : Nat} (h : Sorted b)
    (x : corner b p) (y : corner b q) (diff : p≠q) (pq : near n p q) :
    b.a ≤ n := by
  obtain ⟨_,ab,bc⟩ := h
  obtain ⟨i,j,k⟩ := x
  obtain ⟨u,v,w⟩ := y
  obtain ⟨a,a',d,d',e,e'⟩ := pq
  apply Nat.le_of_not_gt
  intro bad
  have X := axis.near_eq bad i u a a'
  have Y := axis.near_eq (by omega) j v d d'
  have Z := axis.near_eq (by omega) k w e e'
  exact diff (by cases p; cases q; simp_all)

theorem second {b : Box} {p q r : Pt} {n : Nat} (h : Sorted b)
    (x : corner b p) (y : corner b q) (z : corner b r)
    (a1 : p≠q) (a2 : p≠r) (a3 : q≠r)
    (pq : near n p q) (pr : near n p r) : b.b ≤ n := by
  obtain ⟨_,_,bc⟩ := h
  obtain ⟨i,j,k⟩ := x
  obtain ⟨u,v,w⟩ := y
  obtain ⟨f,g,h'⟩ := z
  obtain ⟨_,_,d,d',e,e'⟩ := pq
  obtain ⟨_,_,D,D',E,E'⟩ := pr
  apply Nat.le_of_not_gt
  intro bad
  have y1 := axis.near_eq bad j v d d'
  have y2 := axis.near_eq bad j g D D'
  have z1 := axis.near_eq (by omega) k w e e'
  have z2 := axis.near_eq (by omega) k h' E E'
  have h : p.x=q.x ∨ p.x=r.x ∨ q.x=r.x := by unfold axis at i u f; omega
  cases p;cases q;cases r
  simp only [ne_eq,Pt.mk.injEq] at a1 a2 a3
  dsimp only at h y1 y2 z1 z2
  omega

def area (d : Box) := 2*(d.a*d.b+(d.a+d.b)*d.c)

theorem sameByArea {b d : Box} (x : b.a=d.a) (y : b.b=d.b)
    (pos : 0<d.a) (h : area b=area d) : b=d := by
  unfold area at h
  rw [x,y] at h
  have z : b.c=d.c := Nat.eq_of_mul_eq_mul_left (by omega : 0<d.a+d.b) (by omega)
  cases b; cases d; simp_all

structure Paper where
  area : Nat
  P : Nat
  pos : 0 < P
  w : Word
  F : Word
  hf : Prim w F
  turn : ∀ s, F (s+P)-F s=4
  V : Type
  rim : Int → V
  periodic : ∀ s, rim (s+P)=rim s
  edge : V → V → Prop

def Paper.slot (S : Paper) (s : Int) (i : Nat) := S.rim (s+i)

/-- Every step of a geometric edge has at least one paper representative. -/
def Steps (S : Paper) (π : S.V → Pt) (f : Nat → Pt) (n : Nat) :=
  ∀ i, i<n → ∃ a b, S.edge a b ∧ π a=f i ∧ π b=f (i+1)

structure SolidMap (S : Paper) (d : Box) (π : S.V → Pt) : Prop where
  sorted : Sorted d
  area : Grid.area d=S.area
  unit : ∀ a b, S.edge a b → near 1 (π a) (π b)
  alongX : Steps S π east d.a
  alongY : Steps S π north d.b
  exposed : ∀ p, corner d p → ∃ x, π x=p

def Finer {α : Type} (π ρ : α → Pt) := ∀ i j, π i=π j → ρ i=ρ j

variable {S : Paper} {d b : Box} {π ρ : S.V → Pt}

/-- Lift a straight edge one unit at a time. Consecutive lifts need not
    touch on the paper. Equality of their images survives by the kernel. -/
theorem Steps.transfer {f : Nat → Pt} {n : Nat} (h : Steps S π f n)
    (v : SolidMap S b ρ) (incl : Finer π ρ) {i j : S.V}
    (p : π i=f 0) (q : π j=f n) : near n (ρ i) (ρ j) := by
  induction n generalizing j with
  | zero =>
    rw [incl _ _ (p.trans q.symm)]
    simp [near]
  | succ n ih =>
    obtain ⟨x,y,xy,a,e⟩ := h n (by omega)
    rw [incl _ _ (q.trans e.symm)]
    exact (ih (fun u l => h u (by omega)) a).step (v.unit _ _ xy)

theorem compare (A : SolidMap S d π) (B : SolidMap S b ρ)
    (f : Finer π ρ) (g : Finer ρ π)
    (corners : ∀ i, corner d (π i) → corner b (ρ i)) :
    b.a ≤ d.a ∧ b.b ≤ d.b := by
  obtain ⟨pos,ab,bc⟩ := A.sorted
  have O : corner d origin := by simp [corner,axis,origin]
  have X : corner d (east d.a) := by simp [corner,axis,east]
  have Y : corner d (north d.b) := by simp [corner,axis,north]
  obtain ⟨o,ho⟩ := A.exposed _ O
  obtain ⟨x,hx⟩ := A.exposed _ X
  obtain ⟨y,hy⟩ := A.exposed _ Y
  have a := corners o (by rwa [ho])
  have c := corners x (by rwa [hx])
  have e := corners y (by rwa [hy])
  have h1 : ρ o≠ρ x := by
    intro h
    have k := g _ _ h
    rw [ho,hx] at k
    simp [origin,east] at k
    omega
  have h2 : ρ o≠ρ y := by
    intro h
    have k := g _ _ h
    rw [ho,hy] at k
    simp [origin,north] at k
    omega
  have h3 : ρ x≠ρ y := by
    intro h
    have k := g _ _ h
    rw [hx,hy] at k
    simp [east,north] at k
    omega
  have m := A.alongX.transfer B f ho hx
  have n := A.alongY.transfer B f ho hy
  exact ⟨shortest B.sorted a c h1 m,
         second B.sorted a c e h1 h2 h3 (by unfold near at *; omega) n⟩

end Nets.Grid
