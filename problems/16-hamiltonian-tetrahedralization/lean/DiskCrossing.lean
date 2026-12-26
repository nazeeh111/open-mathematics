import Std

/-!
Metric and interval lemmas for paths in triangulated disks.
The hypotheses below are abstract properties of intervals and integer
metrics. No particular embedded graph, coordinate data or drawing is
assumed to satisfy them in this file.
-/

namespace ContactDisk

/-- A nonempty closed integer interval, with a flag at either end. -/
structure Span where
  lo : Int
  hi : Int
  left : Bool
  right : Bool
  ordered : lo ≤ hi

def Span.size (p : Span) : Nat := (p.hi - p.lo).toNat

/-- A maximum exists even if the underlying set of objects is infinite. -/
theorem boundedWitness {α : Type} (P : α → Prop) (w : α → Nat) (B : Nat)
    (cap : ∀ a, P a → w a ≤ B) (ne : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → w b ≤ w a := by
  induction B with
  | zero =>
    obtain ⟨a, ha⟩ := ne
    refine ⟨a, ha, fun b hb => ?_⟩
    have := cap b hb
    omega
  | succ B ih =>
    by_cases z : ∃ a, P a ∧ w a = B + 1
    · obtain ⟨a, ha, hw⟩ := z
      exact ⟨a, ha, fun b hb => by rw [hw]; exact cap b hb⟩
    · apply ih
      intro a ha
      have hl := cap a ha
      have hn : w a ≠ B + 1 := fun he => z ⟨a, ha, he⟩
      omega

/-- A bounded family cannot cover the line when each interval can
be joined to a neighbor extending beyond a flagged end. -/
theorem uncovered (P : Span → Prop) (B : Nat)
    (bound : ∀ p, P p → p.size ≤ B)
    (flag : ∀ p, P p → p.left = true ∨ p.right = true)
    (join : ∀ p q, P p → P q → p.lo < q.lo → q.lo ≤ p.hi + 1 →
       p.hi < q.hi → (p.right = true ∨ q.left = true) →
       ∃ z, P z ∧ z.lo ≤ p.lo ∧ q.hi ≤ z.hi) :
    ∃ k : Int, ∀ p, P p → k < p.lo ∨ p.hi < k := by
  by_cases ne : ∃ a, P a
  · obtain ⟨a, ha, maxa⟩ := boundedWitness P Span.size B bound ne
    have ao := a.ordered
    rcases flag a ha with l | r
    · refine ⟨a.lo - 1, fun p hp => ?_⟩
      have h := maxa p hp
      unfold Span.size at h
      by_cases u : p.lo ≤ a.lo - 1 ∧ a.lo - 1 ≤ p.hi
      · obtain ⟨z, hz, h1, h2⟩ := join p a hp ha (by omega) (by omega)
          (by omega) (.inr l)
        have k := maxa z hz
        unfold Span.size at k
        omega
      · omega
    · refine ⟨a.hi + 1, fun p hp => ?_⟩
      have h := maxa p hp
      unfold Span.size at h
      by_cases u : p.lo ≤ a.hi + 1 ∧ a.hi + 1 ≤ p.hi
      · obtain ⟨z, hz, h1, h2⟩ := join a p ha hp (by omega) (by omega)
          (by omega) (.inl r)
        have k := maxa z hz
        unfold Span.size at k
        omega
      · omega
  · exact ⟨0, fun p hp => (ne ⟨p,hp⟩).elim⟩

/-- From avoiding a single occurrence at cost at most one to a
bound for every number of occurrences. -/
theorem repeatedBound (P : Nat → Nat → Prop)
    (one : ∀ c, P c 1 → 2 ≤ c)
    (reduce : ∀ c n, P c n → 2 ≤ n →
       ∃ d r, P d r ∧ d + 2 ≤ c ∧ n ≤ r + 1)
    (c n : Nat) (h : P c n) : 2*n ≤ c := by
  induction c using Nat.strongRecOn generalizing n with
  | ind c ih =>
    by_cases k : 2 ≤ n
    · obtain ⟨d,r,y,hd,hr⟩ := reduce c n h k
      have := ih d (by omega) r y
      omega
    · by_cases j : n = 1
      · subst n
        have := one c h
        omega
      · omega

/-- Discrete tree metric given by integer geodesics and the
four-point inequality. -/
structure TreeSpace (Y : Type) where
  d : Y → Y → Nat
  zero : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  between : ∀ x y (s : Nat), s ≤ d x y →
    ∃ w, d w y = s ∧ d x w + s = d x y
  four : ∀ w a x y, d w a + d x y ≤
    max (d w x + d a y) (d w y + d x a)

variable {Y : Type}

/-- Depth below a line. Two sufficiently distant points on opposite
sides of the origin determine both given depths by additivity. -/
structure Spine (D : TreeSpace Y) where
  o : Y
  depth : Y → Nat
  atOrigin : depth o = 0
  ends : ∀ u v, ∃ a b n,
    D.d o a = n ∧ D.d o b = n ∧
    D.d u a + D.d u b = 2*n + 2*depth u ∧
    D.d v a + D.d v b = 2*n + 2*depth v

theorem depthDrop {D : TreeSpace Y} (S : Spine D)
    (u v : Y) (r : Nat) (uv : D.d u v = r)
    (onseg : D.d S.o u + r = D.d S.o v) :
    S.depth u = 0 ∨ S.depth u + r ≤ S.depth v := by
  obtain ⟨a,b,n,ha,hb,h1,h2⟩ := S.ends u v
  have ia := D.four u a S.o v
  have ib := D.four u b S.o v
  rw [D.symm a v] at ia
  rw [D.symm b v] at ib
  have ja := D.tri u S.o a
  have jb := D.tri u S.o b
  rw [D.symm u S.o] at ia ib ja jb
  omega

/-- A pairwise compatible family of balls, possibly infinite, has
a common point satisfying all compatible bounds on its depth.
The index set of the family must be inhabited. -/
theorem balls {D : TreeSpace Y} (S : Spine D) {I J : Type}
    (i₀ : I) (c : I → Y) (r : I → Nat) (f b : J → Nat)
    (pair : ∀ i j, D.d (c i) (c j) ≤ r i + r j)
    (floorBound : ∀ j, f j ≤ b j)
    (tube : ∀ i j, 2*S.depth (c i) + f j ≤ b j + 2*r i) :
    ∃ u, (∀ i, D.d u (c i) ≤ r i) ∧
      ∀ j, 2*S.depth u + f j ≤ b j := by
  let w (i : I) := D.d S.o (c i) - r i
  have cap : ∀ i, True → w i ≤ D.d S.o (c i₀) + r i₀ := by
    intro i _
    have := D.tri S.o (c i₀) (c i)
    have := pair i₀ i
    unfold w
    omega
  obtain ⟨k,_,high⟩ := boundedWitness (fun _ => True) w _ cap ⟨i₀,trivial⟩
  by_cases z : w k = 0
  · refine ⟨S.o,fun i => ?_,fun j => ?_⟩
    · have h := high i trivial
      unfold w at z h
      omega
    · rw [S.atOrigin]
      have := floorBound j
      omega
  have hk : r k ≤ D.d S.o (c k) := by unfold w at z; omega
  obtain ⟨u,hu,hu'⟩ := D.between S.o (c k) (r k) hk
  refine ⟨u,fun i => ?_,fun j => ?_⟩
  · have hm := high i trivial
    have h1 := D.four u (c i) S.o (c k)
    rw [D.symm u S.o] at h1
    have h2 := pair i k
    unfold w at hm
    omega
  · have := floorBound j
    have := tube k j
    have := depthDrop S u (c k) (r k) hu hu'
    omega

/-- Compatibility for adjoining a whole orbit at once. Here dx
measures distances in the source, L is the translation length in the
tree, g and h give the source and target translations. -/
theorem orbitStep {X I J : Type} {D : TreeSpace Y} (S : Spine D)
    (dx : X → X → Nat)
    (symm : ∀ x y, dx x y = dx y x)
    (tri : ∀ x y z, dx x z ≤ dx x y + dx y z)
    (x : X) (i₀ : I) (a : I → X) (c : I → Y)
    (g : J → X → X) (h : J → Y → Y) (L : J → Nat)
    (iso : ∀ j u v, dx (g j u) (g j v) = dx u v)
    (move : ∀ j v, D.d v (h j v) = 2*S.depth v + L j)
    (wind : ∀ j, L j ≤ dx x (g j x))
    (short : ∀ i k, D.d (c i) (c k) ≤ dx (a i) (a k))
    (lifted : ∀ i j, D.d (c i) (h j (c i)) ≤ dx (a i) (g j (a i))) :
    ∃ y, (∀ i, D.d y (c i) ≤ dx x (a i)) ∧
      (∀ j, D.d y (h j y) ≤ dx x (g j x)) := by
  have pair : ∀ i k, D.d (c i) (c k) ≤ dx x (a i) + dx x (a k) := by
    intro i k
    have t := tri (a i) x (a k)
    rw [symm (a i) x] at t
    exact Nat.le_trans (short i k) t
  have tube : ∀ i j, 2*S.depth (c i) + L j ≤ dx x (g j x) + 2*dx x (a i) := by
    intro i j
    have bound := lifted i j
    rw [move] at bound
    have t := tri (a i) x (g j (a i))
    have u := tri x (g j x) (g j (a i))
    rw [iso] at u
    rw [symm (a i) x] at t
    omega
  obtain ⟨y,hy,m⟩ := balls S i₀ c (fun i => dx x (a i)) L
    (fun j => dx x (g j x)) pair wind tube
  exact ⟨y,hy,fun j => by rw [move]; exact m j⟩

#print axioms uncovered
#print axioms repeatedBound
#print axioms depthDrop
#print axioms balls
#print axioms orbitStep

end ContactDisk
