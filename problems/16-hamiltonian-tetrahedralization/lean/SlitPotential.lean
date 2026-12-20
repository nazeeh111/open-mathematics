import Std

/-!
Integer potentials on an oriented network. Both directions of an edge
can have signed lengths. Reachability and nonnegativity on closed walks
give a largest normalized feasible potential. Equality propagates
backwards along every tight path. No planarity is used here.
-/

namespace SlitPotential

structure Graph (V : Type) where
  step : V → V → Prop
  cost : V → V → Int
  ref : V → V → Int

variable {V : Type} (G : Graph V)

def len (x y : V) := G.cost x y - G.ref x y

inductive Walk : V → V → Int → Prop where
  | stay (x : V) : Walk x x 0
  | next {x y z : V} {n : Int} :
    Walk x y n → G.step y z → Walk x z (n + len G y z)

variable {G}

theorem concat {x y z : V} {m n : Int}
    (a : Walk G x y m) (b : Walk G y z n) : Walk G x z (m+n) := by
  induction b with
  | stay => simpa using a
  | next _ e ih => rw [← Int.add_assoc]; exact .next ih e

private theorem nat_min (p : Nat → Prop) (n : Nat) (h : p n) :
    ∃ k, p k ∧ ∀ t, p t → k ≤ t := by
  classical
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases ex : ∃ k, p k ∧ k < n
    · obtain ⟨k,hk,lt⟩ := ex
      exact ih k lt hk
    · refine ⟨n, h, fun k hk => ?_⟩
      exact Nat.le_of_not_gt (fun lt => ex ⟨k,hk,lt⟩)

def Minimum (G : Graph V) (r v : V) (m : Int) : Prop :=
  Walk G r v m ∧ ∀ n, Walk G r v n → m ≤ n

theorem minimum {r v : V}
    (back : ∃ b, Walk G v r b) (there : ∃ a, Walk G r v a)
    (cycles : ∀ s, Walk G r r s → 0 ≤ s) :
    ∃ m, Minimum G r v m := by
  obtain ⟨b,hb⟩ := back
  obtain ⟨a,ha⟩ := there
  have lower (n : Int) (hn : Walk G r v n) : 0 ≤ n+b :=
    cycles _ (concat hn hb)
  let p := fun k : Nat => Walk G r v (k - b)
  have of_walk (n : Int) (hn : Walk G r v n) : p (n+b).toNat := by
    have u := lower n hn
    unfold p
    rw [show ((n+b).toNat : Int) - b = n by omega]
    exact hn
  obtain ⟨k,hk,le⟩ := nat_min p _ (of_walk a ha)
  refine ⟨(k : Int) - b,hk,?_⟩
  intro n hn
  have h := le _ (of_walk n hn)
  have u := lower n hn
  omega

def Feasible (G : Graph V) (h : V → Int) : Prop :=
  ∀ x y, G.step x y → h y ≤ h x + len G x y

def Largest (G : Graph V) (r : V) (h : V → Int) : Prop :=
  h r = 0 ∧ Feasible G h ∧
  ∀ z, z r = 0 → Feasible G z → ∀ v, z v ≤ h v

theorem walk_bound {g : V → Int} (fg : Feasible G g)
    {r v : V} {n : Int} (w : Walk G r v n) : g v ≤ g r + n := by
  induction w with
  | stay => simp
  | next _ e ih =>
    have h := fg _ _ e
    omega

theorem largest (r : V) (both : ∀ v, (∃ a, Walk G r v a) ∧ (∃ b, Walk G v r b))
    (cycles : ∀ s, Walk G r r s → 0 ≤ s) :
    ∃ h, Largest G r h ∧ ∀ v, Minimum G r v (h v) := by
  have hm (v : V) := minimum (both v).2 (both v).1 cycles
  let h (v : V) := Classical.choose (hm v)
  have hmin (v : V) : Minimum G r v (h v) := Classical.choose_spec (hm v)
  refine ⟨h,⟨?_,?_,?_⟩,hmin⟩
  · have u := cycles _ (hmin r).1
    have w := (hmin r).2 0 (.stay r)
    omega
  · exact fun x y e => (hmin y).2 _ (.next (hmin x).1 e)
  · intro z zr f v
    have u := walk_bound f (hmin v).1
    omega

def current (G : Graph V) (h : V → Int) (x y : V) :=
  G.ref x y + h y - h x

theorem bounds {h : V → Int} (fh : Feasible G h) {x y : V}
    (e : G.step x y) (rev : G.step y x) (a : G.ref x y = - G.ref y x)
    (b : G.cost x y = G.cost y x) :
    -G.cost x y ≤ current G h x y ∧ current G h x y ≤ G.cost x y ∧
    current G h x y = -current G h y x := by
  have u := fh x y e
  have v := fh y x rev
  unfold len at u v
  unfold current
  omega

theorem curl (h : V → Int) (x y z : V) :
    current G h x y + current G h y z + current G h z x =
      G.ref x y + G.ref y z + G.ref z x := by
  unfold current
  omega

inductive Tight (G : Graph V) (h : V → Int) : V → V → Prop where
  | stay (v : V) : Tight G h v v
  | next {x y z : V} :
    Tight G h x y → G.step y z → current G h y z = G.cost y z →
      Tight G h x z

theorem propagate {r x y : V} {h g : V → Int}
    (mx : Largest G r h) (gr : g r = 0) (fg : Feasible G g)
    (p : Tight G h x y) (eq : g y = h y) : g x = h x := by
  induction p with
  | stay => exact eq
  | @next y z _ e t ih =>
    apply ih
    have f := fg y z e
    have u := mx.2.2 g gr fg y
    unfold current at t
    unfold len at f
    omega

theorem pinned {r a b c x : V} {h g : V → Int}
    (mx : Largest G r h) (gr : g r = 0) (fg : Feasible G g)
    (opt : g a + g b + g c = h a + h b + h c)
    (reach : Tight G h x a ∨ Tight G h x b ∨ Tight G h x c) :
    g x = h x := by
  have ha := mx.2.2 g gr fg a
  have hb := mx.2.2 g gr fg b
  have hc := mx.2.2 g gr fg c
  rcases reach with p | p | p
  · exact propagate mx gr fg p (by omega)
  · exact propagate mx gr fg p (by omega)
  · exact propagate mx gr fg p (by omega)

theorem edge_fixed {x y : V} {h g : V → Int}
    (hx : g x = h x) (hy : g y = h y) :
    current G g x y = current G h x y := by
  simp only [current, hx, hy]

#print axioms concat
#print axioms minimum
#print axioms walk_bound
#print axioms largest
#print axioms bounds
#print axioms curl
#print axioms propagate
#print axioms pinned
#print axioms edge_fixed

end SlitPotential
