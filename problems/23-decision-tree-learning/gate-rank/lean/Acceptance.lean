import Monotone

/-! Independent uses of the proof interfaces. The last conclusions count
full-cube assignments, including all errors inside truncated leaves. -/

open CubeTree CubeTree.Tree Finset
open scoped Classical
namespace Acceptance
variable {I J : Type}

section
open CubeTree.Sections

theorem universal [Fintype I] (s : Tables I J) (x y : Cube I)
    (ordered : Increasing s) (one : Active (s x)) (two : Active (s y))
    (different : s x ≠ s y) : ∃ i, ∀ U, Block s U → i ∈ U :=
  closure ordered one two different

theorem contract_or_extend [Fintype I] (s : Tables I J) (x y : Cube I)
    (a rep : Bool → J) (inc : Increasing s) (lo : ∀ b, s x (a b) = b)
    (hi : Active (s y) → ∀ b, s y (a b) = b)
    (edge : ∀ b, s x (rep b) = b) (z : J) :
    (Active (s y) → s x z = s y z ∧ s y (rep (s y z)) = s y z) ∨
    ∃ v, (v = z ∨ v = rep (s y z)) ∧ s x v ≠ s y v ∧
      ∃ i, forced (columns s (rows a v)) i ∧ forced s i :=
  refine_or_keep inc x y a rep lo hi edge z
end

theorem prime_count (t : CubeTree.Tree I) (f : (I → Bool) → Bool)
    (T : Finset (I → Bool)) (exactTree : ∀ x, t.eval x = f x)
    (minimal : ∀ x ∈ T, Extreme f x) : T.card ≤ t.leaves :=
  Tree.count t exactTree T minimal

theorem failed_lifts (t : CubeTree.Tree I) (f : (I → Bool) → Bool)
    (P : Finset I) (p : I → Bool) (T B : Finset (I → Bool))
    (exactTree : ∀ x, t.eval x = f x)
    (probes : ∀ x, OnFace P p x → ∀ i ∈ P, t.reads x i)
    (initial : ∀ x ∈ T, Extreme f x)
    (localBad : ∀ x ∈ B, AtFace f P p x ∧ ¬ Extreme f x) :
    T.card + B.card ≤ t.leaves :=
  Tree.excess exactTree probes T B initial localBad

theorem lifted_support (t : CubeTree.Tree I) (f : (I → Bool) → Bool)
    (P : Finset I) (p x : I → Bool) (exactTree : ∀ y, t.eval y = f y)
    (probes : ∀ y, OnFace P p y → ∀ i ∈ P, t.reads y i)
    (minimal : AtFace f P p x) :
    ∀ i, (t.reads x i ∧ x i = f x) ↔
      (i ∈ P ∧ p i = f x) ∨ (i ∉ P ∧ x i = f x) :=
  Tree.signature exactTree probes minimal

theorem terminal_search [Fintype I] [DecidableEq I]
    (ref : CubeTree.Tree I) (P : (I → Bool) → Prop) (xs : List I) (R : RankSearch.Rel I)
    (stop : RankSearch.Stop I) (d k : ℕ)
    (locked : RankSearch.fixed (RankSearch.state P []) xs)
    (sep : ∀ q, stop q 0 = none → Product.Live (RankSearch.state P q) (fun x => ref.eval x))
    (cert : ∀ q j b, stop q j = some b → ∀ x, RankSearch.agrees q x → R x b)
    (size : 2*ref.positives ≤ 2^k)
    (f : (I → Bool) → Bool) (E : Finset (I → Bool))
    (outside : ∀ x b, R x b → x ∉ E → b = f x) :
    ∃ u, RankSearch.solve stop d k xs [] = some u ∧ u.fresh ∧ u.leaves ≤ 2^d ∧
      u.rank ≤ k ∧ 4^d * (u.bad f).card ≤
        4^d * E.card + 3^d * 2^k * Fintype.card (I → Bool) :=
  RankSearch.terminal ref locked sep cert size f E outside

theorem covering [Fintype I] [DecidableEq I] (m : I → ℕ) (M s : ℕ)
    (pM : M > 0) (ps : s > 0) (positive : ∀ i, 0 < m i) (bound : ∀ i, m i ≤ M)
    (P N : Set (I → ℕ)) (apart : ∀ p ∈ P, ∀ q ∈ N, ¬ p ≤ q)
    (budgetP : ∀ p ∈ P, ∏ i ∈ Grid.interior m p, m i ≤ s)
    (budgetN : ∀ q ∈ N, ∏ i ∈ Grid.interior m q, m i ≤ s)
    (gap : ∃ x, Grid.Hole m P N x) :
    ∃ x, Grid.Hole m P N x ∧ ∏ i ∈ Grid.interior m x, m i ≤ M*s^2 :=
  Grid.missing gap apart M s pM ps positive bound budgetP budgetN

theorem mark [DecidableEq I] (K E : Finset I) (f : Finset I → Bool) (i j : I)
    (gate : Swaps.CountGate f E) (change : Swaps.Witness f K i j)
    (inv : K.card ≤ 2 * (K ∩ E).card) :
    (insert i (insert j K)).card ≤ 2 * E.card :=
  Swaps.bound (Swaps.mark gate change inv)

theorem projection (g : I → (J → Bool) → Bool) (w : I → ℕ)
    (f : (I → Bool) → Bool) (t : CubeTree.Tree (I × J))
    (lower : ∀ i, ∀ a : CubeTree.Tree J, (∀ x, a.eval x = g i x) → w i + 1 ≤ a.rank)
    (real : ∀ x : I → J → Bool, t.eval (fun p => x p.1 p.2) = f (fun i => g i (x i))) :
    ∃ a : CubeTree.Tree I, a.weighted w ≤ t.rank ∧ ∀ y, a.eval y = f y :=
  Product.composition (g:=g) t (fun i a ok => lower i a (fun x => ok x trivial)) real

theorem valve_bound (f : (I → Bool) → Bool) (v : Bool) (T : CubeTree.Tree (Sum I Bool))
    (live : ∃ x, f x = v)
    (ok : ∀ x y, T.eval (Sum.elim x y) = valve v (f x) y) :
    ∃ a : CubeTree.Tree I, (∀ x, a.eval x = f x) ∧ a.reward v + 1 ≤ T.reward v := by
  obtain ⟨x,hx⟩ := live
  obtain ⟨a,ev,c⟩ := valve_cost (f:=f) (v:=v) (P:=fun _ => True) T
    ⟨x,trivial,hx⟩ (fun z y _ => ok z y)
  exact ⟨a,fun z => ev z trivial,c⟩

theorem assembler (t : CubeTree.Tree I) (r j a : ℕ) (hr : r ≥ 2) (debt : j ≤ 2)
    (legal : Assembly r j a t) (limit : a ≤ r) : t.rank ≤ 7*r :=
  tree_bound hr debt legal limit

theorem truncation [Fintype I] [DecidableEq I] (t : CubeTree.Tree I) (d : ℕ)
    (f : (I → Bool) → Bool) (fresh : t.fresh)
    (ok : ∀ x, t.long x d = false → t.eval x = f x) :
    (t.cap d).leaves ≤ 2^d ∧
    4^d * ((t.cap d).bad f).card ≤ 3^d * 2^t.rank * Fintype.card (I → Bool) :=
  Tree.compile t d fresh f ok

section
variable [DecidableEq I] [Fintype I]

theorem final_loop (s : ℕ) (f : (I → Bool) → Bool) (t : CubeTree.Tree I)
    (inc : Up f) (agrees : ∀ x, t.eval x = f x) (bound : t.leaves ≤ s)
    (order : List I) (all : ∀ i, i ∈ order) (build : Builder I)
    (sound : SoundBuilder f s build) :
    learn order f build s [] = f :=
  exact_loop inc agrees bound all sound

theorem result (f : (I → Bool) → Bool) (t ref : CubeTree.Tree I) (s l e r c k : ℕ)
    (order : List I) (build : Builder I) (inc : Up f) (real : ∀ x, ref.eval x = f x)
    (size : ref.leaves ≤ s) (bits : s ≤ 2^l) (all : ∀ i, i ∈ order)
    (sound : SoundBuilder f s build) (base : r ≤ ref.rank) (hr : 2 ≤ r)
    (hc : c ≤ 2) (legal : Assembly r c k t) (lim : k ≤ r)
    (fresh : t.fresh)
    (ok : ∀ x, t.long x (3*(7*l+e)) = false → t.eval x = learn order f build s [] x) :
    (t.cap (3*(7*l+e))).leaves ≤ 2^(3*(7*l+e)) ∧
    2^e * ((t.cap (3*(7*l+e))).bad f).card ≤ Fintype.card (I → Bool) :=
  learner inc real size bits all sound base hr hc legal lim fresh ok
end

section
open CubeTree.Activation
variable [DecidableEq I]

theorem address (z : Finset I) (markAt : I → Bool → Bool)
    (v w : Finset I) (a q : ℕ) (inc : w ⊆ v)
    (lo : 89*q ≤ w.card) (hi : v.card ≤ 91*q)
    (bound : 1005*q ≤ a + (hits z markAt v).card) :
    1003*q ≤ a + (hits z markAt w).card :=
  transfer z markAt v w a q inc lo hi bound

theorem count_cost (x z out fx fz bad : Finset I) (cost : I → ℕ)
    (ref : I → Bool) (v : Bool) (n q : ℕ) (small : bad.card ≤ q)
    (gx : Prefix q bad fx x ref v) (gz : Prefix q bad fz z ref v)
    (hx : 1003*q ≤ fx.card) (hz : 88*q ≤ fz.card) (ho : 75*q ≤ out.card)
    (xz : Disjoint x z) (xo : Disjoint x out) (zo : Disjoint z out)
    (paid : ∀ i ∈ x ∪ z ∪ out, i ∉ bad → n ≤ cost i) :
    2240 * q * n ≤ ∑ i ∈ x ∪ z ∪ out, cost i :=
  Activation.bill x z out fx fz cost n small gx gz hx hz ho xz xo zo paid

open CubeTree.Interleave

theorem adaptation (legal : I → J → J → J → Prop) (test : I → J → Prop)
    (m : I → ℕ) (V : I → J → ℕ)
    (pay : ∀ i s, test i s → m i ≤ V i s)
    (super : ∀ i s a b, legal i s a b → V i a + V i b ≤ 2 * V i s)
    (S : Finset I) (t : Protocol I J) (x : I → J) (d : ℕ) (ok : Allowed legal t x) :
    wins test S t d x * (∏ i ∈ S, m i) ≤ 2^d * total V S x :=
  Interleave.product legal test m V pay super S t x d ok
end

section
variable [DecidableEq I]

theorem mass [Fintype I] (t : CubeTree.Tree I) (f : (I → Bool) → Bool)
    (ok : ∀ x, t.eval x = f x) :
    (∑ S : Finset I, Tree.necessary f S) ≤ t.leaves * Fintype.card (I → Bool) :=
  t.necessary_total f ok

theorem reset [Fintype I] {d : ℕ} (p : Reset.Plan I d) (f : Reset.Rule I)
    (ok : Reset.named p f) :
    ∃ t : CubeTree.Tree I, t.fresh ∧ t.leaves ≤ Reset.leaves p ∧
      2^d * Reset.dist f (fun x => t.eval x) ≤ Reset.risk p f + 2 * Reset.penalty p f f :=
  Reset.comparator p f ok

theorem moment [Fintype J] {X : Type}
    (A B : I → J → ℚ) (m v : I → X → ℚ) (S : Finset I) (x : I → X) (w : J → ℚ)
    (ok : I → X → X → X → Prop)
    (floor : ∀ i z, m i z ^ 2 ≤ v i z)
    (fair : ∀ i y l r, ok i y l r → m i l + m i r = 2 * m i y)
    (cost : ∀ i y l r, ok i y l r → v i l + v i r ≤ 2 * v i y)
    (p : Interleave.Protocol I X) (h : Interleave.Allowed ok p x) :
    Moments.payout A B m S w p x ≤ Moments.kernel A B m v S x w :=
  Moments.adaptive A B m v S x w ok floor fair cost p h

theorem product_support (V : Finset I) (a : Shadow.Coeff I) :
    (Shadow.shadow V a).card ≤
      (Shadow.support V a).card * (Shadow.support V (Shadow.complement V a)).card :=
  Shadow.two_orientations V a

theorem translate (V : Finset I) (a : Shadow.Coeff I) (S : Finset I) :
    Shadow.evaluate (Shadow.complement V a) S = Shadow.evaluate a (V \ S) :=
  Shadow.at_complement V a S
end

theorem transfer_budget (u : ℕ → ℕ → ℚ) (nn : ∀ i b, 0 ≤ u i b)
    (step : ∀ i b, u (i+1) b ≤ Iteration.stabilize (u i b))
    (cross : ∀ i b, 0 < b → u i b ≤ 1/100 → u (i+1) (2*b) ≤ 39/40)
    (base : u 0 1 ≤ 1/100) (t : ℕ) : u (14*t) (2^t) ≤ 1/100 :=
  Iteration.double u nn step cross base t

theorem walsh_certificate :
    Ten.energy 0 = 0 ∧ Ten.energy 1 = 500 ∧ Ten.energy 2 = 160 ∧
    Ten.energy 3 = 40 ∧ Ten.energy 4 = 0 ∧ Ten.energy 5 = 4 :=
  Ten.spectrum

section
variable [Fintype I] [DecidableEq I] [Fintype J]

theorem face_pool (t : CubeTree.Tree I) (f : Reset.Rule I) (ok : ∀ x, t.eval x = f x)
    (w : J → ℕ) (z : J → Faces.Face I) (pool : Finset (Finset I)) (a : ℕ)
    (large : ∀ S ∈ pool, a ≤ Faces.batch f w z S) :
    pool.card * a ≤ (∑ j, w j) * (t.leaves * Fintype.card (I → Bool)) :=
  Faces.cutoff t f ok w z pool a large

theorem face_width (t : CubeTree.Tree I) (f : Reset.Rule I) (ok : ∀ x, t.eval x = f x)
    (w : J → ℕ) (z : J → Faces.Face I) (S : Finset I) :
    2^S.card * Faces.batch f w z S ≤
        (∑ j, w j) * (t.leaves * Fintype.card (I → Bool)) :=
  Faces.width t f ok w z S

theorem edge_minimum {d : ℕ} (p : Reset.Plan I d) (f : Reset.Rule I)
    (ok : Reset.permitted p) (bias : Reset.positive f)
    (best : Reset.charge p f ≤ Reset.charge (.stop (d:=d) true) f) :
    Reset.allTrue p := Reset.optimum p f ok bias best

theorem edge_gap {d : ℕ} (p : Reset.Plan I d) (f : Reset.Rule I)
    (ok : Reset.permitted p) (bias : Reset.positive f) (labels : Reset.named p f) :
    2^d * Reset.dist f (fun _ => true) ≤ Reset.risk p f + 2 * Reset.penalty p f f :=
  Reset.comparison_gap p f ok bias labels

variable [DecidableEq J]

theorem catalogue {C Z : Type} [Fintype C] [Fintype Z] (center : C → Z → I → Bool)
    (e : C → J ↪ I) (B : Finset J) (bad : Finset (Equiv.Perm I)) (t : ℕ)
    (detected : ∀ p ∈ bad, t ≤
        ∑ c, ∑ u, if p ∈ Placement.hits (center c u) (e c) B then 1 else 0) :
    bad.card * t * Nat.choose (Fintype.card J) B.card ≤
      Fintype.card C * (Fintype.card Z * Fintype.card (Equiv.Perm I)) :=
  Placement.catalogue center e B bad t detected

omit [Fintype I] [DecidableEq I] in
theorem ignored_probe (h rest : I → Bool) (armed : I → Finset J) (pool event : Finset I)
    (inside : event ⊆ pool) (ok : ∀ x ∈ event, rest x = false ∧ ∃ j, armed x = {j}) :
    event.card * Fintype.card (J → Bool) ≤ 2 * ∑ x ∈ pool, Hidden.misses h rest armed x :=
  Hidden.fresh_bit h rest armed pool event inside ok

end
theorem list_split [DecidableEq I] (f : (I → Bool) → Bool) (k : ℚ) (hk : 0 ≤ k)
    (best : ∃ x, Packing.Cap f x k) (T : Bool → Finset J)
    (F : Bool → J → Finset I) (w : Bool → J → ℚ)
    (hw : ∀ b, ∀ j ∈ T b, 0 ≤ w b j)
    (pos : ∀ b, 0 < (∑ j ∈ T b, w b j))
    (force : ∀ b, ∀ j ∈ T b, Packing.Forces f b (F b j)) :
    ∃ b, Packing.Heavy (T b) (F b) (w b) k :=
  Packing.either f k hk best T F w hw pos force

theorem nested_groups [DecidableEq I] (t : CubeTree.Tree I) (z : Bool)
    (live : 0 < t.cherries) :
    ∃ (label : (I → Bool) → Fin t.cherries) (C : (I → Bool) → Set I),
    (∀ x y, label x = label y → C x ⊆ C y ∨ C y ⊆ C x) ∧
    ∀ x, t.Witnessed z x → (∀ i ∈ C x, x i = z) ∧
      ∀ i j, x i = z → x j = z → i ∉ C x → j ∉ C x → i = j :=
  t.witnessed_cover z live

theorem product_bill [Fintype I] [DecidableEq I] (F : I → Cone.Partial J)
    (u : Cone.Partial J → ℕ) (price : Cone.Prices u)
    (t : CubeTree.Tree (I × J)) (ok : Cone.together F t) (active : ∃ i, Cone.has (F i) false) :
    (∏ i, u (F i)) ≤ 2*t.cherries :=
  Cone.product F u price t ok active

theorem charge_count (k m r t : ℕ) (w : ℕ → ℕ)
    (steps : Bill.drops k w t) (hk : 0 < k) (hm : 0 < m)
    (start : w 0 ≤ 2^r*m) (live : ∀ i < t, m ≤ w i) :
    t ≤ (r+1)*k :=
  Bill.bill steps hk r hm start live

theorem private_transversal (G : Set (Set I)) (H B : Set I)
    (run : Leader.Trace G H) (sub : B ⊆ H) (hit : Leader.Hits G B) : H ⊆ B :=
  Leader.minimal run sub hit

theorem same_zeros (t : CubeTree.Tree I) (x y : I → Bool)
    (same : ∀ i, (t.reads x i ∧ x i = false) ↔ (t.reads y i ∧ y i = false)) :
    t.address x = t.address y :=
  t.zero_leaf x y same

theorem unseen [DecidableEq I] [Fintype I] {A : Type} (t : CubeTree.Tree J)
    (word : (I → A) → J → Bool) (empty : J → Bool) (event : Finset (I → A))
    (fiber : ℕ → I → Finset A)
    (miss : ∀ x ∈ event, ∀ i, t.reads (word x) i → word x i = empty i)
    (allowed : ∀ x ∈ event, ∀ i, x i ∈ fiber (t.address (word x)) i)
    (r : I → ℕ) (bound : ∀ l, ∀ i, (fiber l i).card ≤ r i) :
    event.card ≤ ∏ i, r i :=
  Selector.missed t word empty event fiber miss allowed r bound

theorem collisions [DecidableEq I] (W : Finset I) (S : Finset J) (B : J → Finset I)
    (sub : ∀ j ∈ S, B j ⊆ W) (h : ℕ)
    (limit : ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      (S.filter (fun j => a ∈ B j ∧ b ∈ B j)).card ≤ h) :
    ∑ j ∈ S, (B j).card^2 ≤ W.card * (W.card*h + S.card) :=
  Selector.large_fibers W S B sub h limit

theorem reserve_path (l p c : ℕ) (positive : 0 < p)
    (tr : Reserve.Trace l p p c) : c ≤ l :=
  Reserve.path_budget positive tr

theorem merge_reserves (a b c d A B : ℕ) (x : a+c ≤ A) (y : b+d ≤ B) :
    Reserve.w a b * Reserve.w c d ≤ Reserve.w A B :=
  Reserve.joined x y

theorem profile_cost [Fintype I] [Fintype J] [DecidableEq J] (X : I → Finset J)
    (used : ∀ i, (X i).Nonempty) (separate : ∀ i k, i ≠ k → Disjoint (X i) (X k))
    (W Q : I → ℕ) (w q : J → ℕ) (s : ℕ)
    (res : ∀ i, Reserve.cost w (X i) ≤ W i)
    (prices : ∀ i, Q i ≤ Reserve.cost q (X i)) :
    Reserve.bill W Q s ≤ Reserve.bill w q s :=
  Reserve.coarse_bill X used separate W Q w q s res prices

theorem control_depth (t : ℕ) (h : t ∈ Six.controls) : Six.Strategy t 5 Six.full :=
  Six.five t h

theorem low_faces : Six.controls.map Six.counts =
    [[11,11,11,10,9,9],[20,20,18,19,12,14],
     [11,12,13,13,13,11],[20,21,20,22,16,16]] :=
  Six.faces

theorem promised [DecidableEq I] (e : Bool → J) (H : (I → Bool) → Bool)
    (R S : I → J → Bool) (r : Committed.Normal e R) (s : Committed.Normal e S)
    (agree : Committed.outer H R = Committed.outer H S)
    (A T : Finset I) (y z : I → Bool) (changed : ∀ i ∈ A, i ∉ T → R i ≠ S i) :
    Committed.diag e H R (Committed.put A y z) =
      Committed.diag e H S (Committed.put (A ∩ T) y z) :=
  Committed.retain_touched r s agree A T y z changed

theorem clique_use {V : Type} (block : V → I) (used : Set V)
    (masks : J → Set V) (edge : I → I → Prop) (i : I)
    (union : ∀ v ∈ used, ∃ j, v ∈ masks j)
    (clique : ∀ j, ∀ u ∈ masks j, ∀ v ∈ masks j, block u ≠ block v → edge (block u) (block v))
    (needed : ∀ j, ¬ ∀ v ∈ used, block v = i → ∃ k, k ≠ j ∧ v ∈ masks k)
    (v : V) (hv : v ∈ used) (other : i ≠ block v) : edge i (block v) :=
  Committed.all_meet block used masks edge i union clique needed v hv other

theorem stopped_cost [DecidableEq I] [Fintype I] {d : ℕ}
    (p : Reset.Plan I d) (f : Reset.Rule I) (v : ℕ)
    (cut : Reset.Frontier p f f v) : v ≤ Reset.charge p f :=
  Reset.true_root cut

theorem common_words [Fintype I] (u v : I → Bool) (f g : J → Bool) (t : ℕ)
    (cover : ∀ y, ∃ a : Finset I, t ≤ a.card ∧ ∀ x ∈ a, u x = f y ∧ v x = g y)
    (close : (∑ x, if u x = v x then 0 else 1) < t) :
    f = g :=
  Simulation.transfer u v f g t cover close

theorem raw_to_slots [DecidableEq I] [Fintype I]
    (Q : Cone.Partial I) (F : I → Cone.Partial J) (t : CubeTree.Tree (I × J))
    (ok : Slot.raw Q F t) (adm : ∀ i, Slot.fits (F i)) (live : ∀ i, 0 < Slot.v (F i)) :
    ∃ q : CubeTree.Tree I, Cone.agrees Q q ∧ Slot.fee (fun i => Slot.v (F i)) q ≤ max 1 t.cherries :=
  Slot.separator Q F t ok adm live

theorem ranked_slots [Fintype I] [Fintype J] (f : I → J) (hf : Function.Injective f)
    (V W : I → ℕ) (v w : J → ℕ)
    (costs : ∀ i, v (f i) ≤ V i) (prices : ∀ i, w (f i) ≤ W i)
    (lower : ∀ i, W i ≤ V i) {s : ℕ} (A : Finset I)
    (paid : Reserve.cost V A ≤ s) :
    (Ranked.competitors W A).card ≤ (Ranked.capacity v w s).card :=
  Ranked.rank_bound f hf V W v w costs prices lower A paid

theorem fit_paths {K : Type} [DecidableEq I] [Fintype I] [Fintype K]
    (Q : Cone.Partial I) (F : I → Cone.Partial J) (t : CubeTree.Tree (I × J))
    (ok : Slot.raw Q F t) (adm : ∀ i, Slot.fits (F i)) (live : ∀ i, 0 < Slot.v (F i))
    (f : I → K) (hf : Function.Injective f)
    (W : I → ℕ) (u w : K → ℕ)
    (costs : ∀ i, u (f i) ≤ Slot.v (F i)) (prices : ∀ i, w (f i) ≤ W i)
    (lowerPrice : ∀ i, W i ≤ Slot.v (F i))
    {s b : ℕ} (size : max 1 t.cherries ≤ s) (big : (Ranked.capacity u w s).card ≤ b)
    (keep : Finset (Finset I))
    (take : ∀ B, (Ranked.competitors W B).card ≤ b → B ∈ keep) :
    ∃ q : CubeTree.Tree I, Cone.agrees Q q ∧ ∀ y, (Slot.visited y q).powerset ⊆ keep :=
  Slot.shortlist Q F t ok adm live f hf W u w costs prices lowerPrice size big keep take

theorem known_positions (g : (I → Bool) → Bool) (M : Set I) (P : Cone.Partial I)
    (total : ∀ x, ∃ b, P x b)
    (forces : ∀ x y b, P x b → (∀ i ∈ M, x i = y i) → g y = b)
    (i : I) (x y : I → Bool) (same : ∀ j, j ≠ i → x j = y j)
    (active : g x ≠ g y) : i ∈ M :=
  Slot.mentioned g M P total forces i x y same active

theorem postpone {t q : Defer.Program I J} {S : Set (I → Bool)} {m : ℕ} {y : J → Bool}
    (path : Defer.Prefix t y q S m) (i : J) (x : I → Bool) (hx : x ∈ S)
    (z : J → Bool) (agree : ∀ j, j ≠ i → y j = z j)
    (flip : t.eval (Defer.input x y) ≠ t.eval (Defer.input x z))
    (w : J → ℕ) (pos : ∀ u, 0 < w u)
    (v : ℕ) (limit : ∀ u, 2 ^ Defer.wrong u y t * Defer.charge w u y t ≤ 2*v) :
    2^m * w i ≤ 2*v :=
  Defer.prefix_bound w pos path i x hx z agree flip v limit

theorem one_projection {K : Type} {t : Defer.Program I J} {S : Set (I → Bool)}
    {m : ℕ} {y : J → Bool} {b : Bool} (path : Defer.Prefix t y (.leaf b) S m)
    {z : K → (J → Bool) → Bool} (sep : Defer.separate z)
    (L U : I → Bool) (low : L ∈ S) (high : U ∈ S)
    (lo : Defer.simple z (fun d => t.eval (Defer.input L d)))
    (hi : Defer.simple z (fun d => t.eval (Defer.input U d)))
    {i j : K}
    (lower : ∀ d, t.eval (Defer.input L d) = true → z i d = true ∧ z j d = true)
    (upper : ∀ d, (z i d = true ∨ z j d = true) → t.eval (Defer.input U d) = true) :
    i = j :=
  Defer.one_left path sep L U low high lo hi lower upper

theorem spare_units {a b k c P v : ℕ} (pos : 0 < P) (fits : P ≤ v)
    (gap : 2*P ≤ v ∨ 2 ≤ c) (paid : 2^(k+8*c) ≤ P^18)
    (first : 2^a * P ≤ 2*v) (last : 2^b * P ≤ 2*v) :
    2^(k+a+b+14) ≤ v^18 :=
  Phases.spare (a := a) (b := b) (k := k) (c := c) (P := P) (v := v)
    pos fits gap paid first last

theorem large_slot {a b k P v u w : ℕ} (big : v < 2*P)
    (first : 2^a * P ≤ 2*v) (last : 2^b * P ≤ 2*v)
    (child : 2^(k+12) ≤ u^2) (parent : 2*u ≤ w) :
    2^(k+a+b+12) ≤ w^2 :=
  Phases.large (a := a) (b := b) (k := k) (P := P) (v := v) (u := u) (w := w)
    big first last child parent

theorem discard_misses [DecidableEq J] (x : I → Bool) (p : Defer.Program I J)
    (H : Finset J) (F : Finset (J → Bool)) (sgn : (J → Bool) → ℤ)
    (closed : ∀ y ∈ F, ∀ i ∈ H, Survey.change i y ∈ F)
    (neg : ∀ y ∈ F, ∀ i ∈ H, sgn (Survey.change i y) = -sgn y) :
    (∑ y ∈ F, if p.eval (Defer.input x y) then sgn y else 0) =
    ∑ y ∈ F, if H ⊆ Survey.readSet x y p then
      (if p.eval (Defer.input x y) then sgn y else 0) else 0 :=
  Survey.cancellation x p H F sgn closed neg

theorem viable_probe [DecidableEq J] {p q : Defer.Program I J}
    {S : Set (I → Bool)} {m v a : ℕ} {y : J → Bool}
    (path : Defer.Prefix p y q S m) (w : J → ℕ) (pos : ∀ i, 0 < w i) (H : Finset J)
    (limit : ∀ u, 2 ^ Defer.wrong u y p * Defer.charge w u y p ≤ 2*v)
    (ext : ∃ x ∈ S, H ⊆ Survey.readSet x y p) (spent : a ≤ m+1) :
    2^a * Reserve.cost w H ≤ 4*v :=
  Survey.last_probe (v := v) (m := m) (a := a) path w pos H limit ext spent

theorem exact_support [DecidableEq J] {H S : Finset J} (lo : Survey.Face H false)
    (hi : Survey.Face H true) (nonempty : H.Nonempty)
    (g : (J → Bool) → Bool) (e : Bool) (form : Survey.pureOn g S e) :
    (Survey.diff lo g ≠ 0 ∧ Survey.diff hi g ≠ 0) ↔ H = S :=
  Survey.both lo hi nonempty g e form

theorem contains_set [DecidableEq J] {H S : Finset J} (lo : Survey.Face H false)
    (hi : Survey.Face H true) (nonempty : H.Nonempty)
    (g : (J → Bool) → Bool) (e : Bool) (form : Survey.pureOn g S e) :
    (Survey.diff lo g ≠ 0 ∨ Survey.diff hi g ≠ 0) ↔ H ⊆ S :=
  Survey.either lo hi nonempty g e form

theorem costly_slots [DecidableEq J] (w : J → ℕ) (positive : ∀ i, 0 < w i)
    (S D : Finset J) (q v : ℕ) (hit : S ⊆ D)
    (budget : Reserve.cost w D ≤ v) (big : v ≤ 2^q * Reserve.cost w S) :
    Survey.high w D q ⊆ S :=
  Survey.inside w positive S D q v hit budget big

theorem surveyed_weight [DecidableEq J] (w : J → ℕ) (positive : ∀ i, 0 < w i)
    (S D : Finset J) (q v r : ℕ) (hit : S ⊆ D)
    (budget : Reserve.cost w D ≤ v) (big : v ≤ 2^q * Reserve.cost w S)
    (few : S.card ≤ r) : v ≤ 2^((r+1)*q) * Reserve.cost w (Survey.high w D q) :=
  Survey.keep_weight w positive S D q v r hit budget big few

theorem forcing_run {m q p v : ℕ} (pos : 0 < p) (big : v ≤ 2^q * p)
    (path : 2^m * p ≤ 2*v) : m < q+2 :=
  Survey.finishes (m := m) (q := q) (p := p) (v := v) pos big path

theorem charged_sections {L t k c P v : ℕ} (pos : 0 < P) (fits : P ≤ v)
    (gap : 2*P ≤ v ∨ 2 ≤ c) (fees : 2^(k+4*L*c) ≤ P^(9*L))
    (mistakes : 2^t * P^L ≤ (2*v)^L) :
    2^(k+t+7*L) ≤ v^(9*L) :=
  Powered.spare (L := L) (t := t) (k := k) (c := c) (P := P) (v := v)
    pos fits gap fees mistakes

theorem charged_large {L k t u w : ℕ} (extra : t ≤ L)
    (child : 2^(k+6*L) ≤ u^L) (parent : 2*u ≤ w) :
    2^(k+t+6*L) ≤ w^L :=
  Powered.large (L := L) (t := t) (k := k) (u := u) (w := w) extra child parent

theorem near_limit {t C P v : ℕ} (many : v < 2*P)
    (payment : 2^t * P^C ≤ (2*v)^C) : t ≤ 2*C :=
  Powered.close (t := t) (C := C) (P := P) (v := v) many payment

theorem fake_pins [DecidableEq I] (F : J → (I → Bool) → Bool)
    (E : J → Finset I) (D : Finset I) (p : I → Bool) (b : Bool)
    (forced : ∀ c x, (∀ i ∈ D, x i = p i) → F c x = b)
    (suff : ∀ c, Hits.Determines (E c) (F c))
    (live : ∀ c, (E c).Nonempty → ∃ x y, F c x ≠ F c y) :
    Hits.Covers D E :=
  Hits.simulation F E D p b forced suff live

theorem replacement [DecidableEq I] (F : (I → Bool) → Bool) (E U : Finset I)
    (a : I → Bool) (h : Hits.Determines E F) :
    Hits.Determines (E \ U) (fun x => F (Hits.patch U a x)) :=
  Hits.shrink h U a

theorem two_measures [DecidableEq I] (A B : J → Finset I) (U : Finset I)
    (a b : ℕ) (ca : ∀ c, (A c).card ≤ a) (cb : ∀ c, (B c).card ≤ b)
    (choice : (Hits.Covers U A ∧ 0 < a) ∨ (Hits.Covers U B ∧ 0 < b)) :
    ∃ u v : ℕ, u+v < a+b ∧ (∀ c, (A c \ U).card ≤ u) ∧ (∀ c, (B c \ U).card ≤ v) :=
  Margin.alternate A B U a b ca cb choice

theorem weighted_deletion [DecidableEq I] (steps : Finset J) (E : J → Finset I)
    (y : J → ℕ) (D U : Finset I) (w : I → ℕ) (r : ℕ)
    (small : ∀ t ∈ steps, (E t).card ≤ r)
    (pays : ∀ t ∈ steps, ∃ i ∈ D, i ∈ E t)
    (within : ∀ i ∈ D, Deductions.load steps E y i ≤ w i)
    (tight : ∀ i ∈ U, Deductions.load steps E y i = w i) :
    (∑ i ∈ U, w i) ≤ r * ∑ i ∈ D, w i :=
  Deductions.hit_price steps E y D U w r small pays within tight

theorem last_query [DecidableEq I] (t : CubeTree.Tree I) (S : Finset I)
    (ne : S.Nonempty) (full : t.eval LastRead.ones = true)
    (miss : ∀ i ∈ S, t.eval (LastRead.flip LastRead.ones i) = false) :
    ∃ j ∈ S, S ⊆ LastRead.path (LastRead.flip LastRead.ones j) t ∧
      t.eval (LastRead.flip LastRead.ones j) = false :=
  LastRead.conjunction t S ne full miss

theorem whole_overflow (x y p g q : ℕ)
    (legal : x+y+p ≤ g+1) (over : q+1 < x+y) :
    p+q < g :=
  Margin.overshoot (x := x) (y := y) (p := p) (g := g) (q := q) legal over

theorem prepaid (a c d r q : ℕ) (gone : 8*c*q < a+d)
    (calls : d ≤ c*q) (probes : a ≤ r) :
    2*c*q ≤ r :=
  Margin.abandon (a := a) (c := c) (d := d) (r := r) (q := q) gone calls probes

theorem pins_again (e f r t : ℕ) (h : f ≤ e+1) (le : r ≤ t) :
    4*f - t ≤ (4*e - r) + 4 :=
  Margin.replay (e := e) (f := f) (r := r) (t := t) h le

theorem scaled_slot (k L child : ℕ) (fee : 2^(k+6*L) ≤ (4*child^9)^L) :
    2^(k+4*L) ≤ child^(9*L) :=
  Margin.slot_price (k := k) (L := L) (child := child) fee

theorem call_fee (u a b : CubeTree.Tree I) :
    Discount.fee (u.plug a b) ≤ Discount.fee u + max (Discount.fee a) (Discount.fee b) :=
  Discount.plug_fee u a b

theorem raw_discount (t : CubeTree.Tree I) (d : ℕ) :
    4*(t.cap d).rank ≤ Discount.fee t + d :=
  Discount.rank_truncated t d

theorem whole_mass [DecidableEq I] [Fintype I] (t : CubeTree.Tree I)
    (f : (I → Bool) → Bool) (d e k : ℕ) (h : d = 8*(k+e))
    (fee : Discount.fee t ≤ k) (fresh : t.fresh)
    (early : ∀ x, t.long x d = false → t.eval x = f x) :
    (t.cap d).leaves ≤ 2^d ∧
    2^e * ((t.cap d).bad f).card ≤ Fintype.card (I → Bool) :=
  Discount.guarantee t f d e k h fee fresh early

theorem counted_directions (P : Cone.Partial J) (t : CubeTree.Tree J) (ok : Cone.agrees P t) :
    4 * (Direction.price false P * Direction.price true P) ≤ t.leaves ^ 2 :=
  Direction.budget ok

theorem control_cost {C : Type} [DecidableEq I]
    (L : Port.Labels C I) (S : Set (C → Bool)) (F : I → Cone.Partial J)
    (b : Bool) (t : CubeTree.Tree (C ⊕ (I × J))) (ok : Port.compare L S F t)
    (fit : ∀ i, Slot.fits (F i)) (can : ∀ i, Cone.has (F i) b) :
    Port.Cover b L (Port.weights b F) S (Direction.count b t) :=
  Port.simulate b t ok fit can

theorem two_bills {C : Type} [DecidableEq I]
    (L : Port.Labels C I) (up : Port.Up L) (F : I → Cone.Partial J)
    (fit : ∀ i, Slot.fits (F i)) (live : ∀ i b, Cone.has (F i) b)
    (u v : CubeTree.Tree (C ⊕ (I × J))) (lo : Port.compare L Set.univ F u)
    (hi : Port.compare L Set.univ F v) :
    Port.Names L (fun i => Direction.price false (F i) * Direction.price true (F i))
      Set.univ (Direction.count false u * Direction.count true v) :=
  Port.continuations up fit live u v lo hi

theorem exit_payment (q K k a b : ℕ) (cap : a+b ≤ k) (pos : 1 ≤ k) (p : 1 ≤ K) :
    max 1 ((q+K)*a) + max 1 ((q+K)*b) ≤ (q+1+K)*k :=
  Port.exit_count q K k a b cap pos p

theorem exact_selector {C : Type} [DecidableEq I] [Fintype C]
    (L : Port.Labels C I) (up : Port.Up L) (F : I → Cone.Partial J)
    (fit : ∀ i, Slot.fits (F i)) (live : ∀ i b, Cone.has (F i) b)
    (u v : CubeTree.Tree (C ⊕ (I × J))) (lo : Port.compare L Set.univ F u)
    (hi : Port.compare L Set.univ F v)
    (pa : 1 ≤ Direction.count false u) (pb : 1 ≤ Direction.count true v)
    (g : I → CubeTree.Tree (I × J)) (K : ℕ) (pos : 1 ≤ K)
    (plans : ∀ i, (g i).leaves ≤ K*(Direction.price false (F i)*Direction.price true (F i))) :
    ∃ t : CubeTree.Tree (C ⊕ (I × J)),
      t.leaves ≤ (2*Fintype.card C+K)*(Direction.count false u * Direction.count true v) ∧
      ∀ x y, t.eval (Sum.elim x y) = Port.answer (L x) (fun i => (g i).eval y) :=
  Port.ordered_tree up fit live u v lo hi pa pb g K pos plans

theorem project_missing [DecidableEq I]
    (f : (I → Bool) → Bool) (r : ℕ) (S : ℕ → Finset I)
    (plays : ∀ t ≤ r, WitnessPlay.phase f r (S t) (S (t+1)))
    (cert : (∃ y, f y = true) → ∃ (H : Finset I) (a : I → Bool),
      H.card ≤ r ∧ WitnessPlay.cert f H a) :
    ∀ y, f y = false :=
  WitnessPlay.projection S plays cert

theorem revealed_bits [DecidableEq I] (seen : ℕ → Finset I) (d t : ℕ)
    (start : seen 0 = ∅)
    (step : ∀ j < t, (seen (j+1) \ seen j).card ≤ d) :
    (seen t).card ≤ t*d :=
  WitnessPlay.discoveries seen d t start step

theorem spoiled_bound [DecidableEq J] (Q : I → Finset J) (m b r : ℕ)
    (bad : Finset I) (T : Finset J)
    (sep : ∀ i j, i ≠ j → (Q i ∩ Q j).card ≤ m)
    (large : ∀ i ∈ bad, r+b*m ≤ (T ∩ Q i).card)
    (cheap : T.card < b*r) : bad.card < b :=
  BoardCuts.few Q m b r bad T sep large cheap

theorem same_code [DecidableEq J] (Q : I → Finset J) (P : I → J → Bool)
    (bad : Finset I) (all spoiled : Finset J) (Z : Finset J)
    (pool : ∀ t, Q t ⊆ all)
    (defect : ∀ t, (Q t).card ≤ 2*(Q t ∩ spoiled).card → t ∈ bad)
    (many : 2^bad.card < Z.card) :
    ∃ i ∈ Z, ∃ j ∈ Z, i ≠ j ∧ ∀ t, P t i ≠ P t j →
      (Q t).card < 2*(Q t ∩ (all \ spoiled)).card :=
  BoardCuts.admissible Q P bad all spoiled Z pool defect many

theorem matched_projection {C : Type} (G : BoardGate.Rules I C J) (x : I) :
    BoardGate.matched G x ↔ ∃ y, BoardGate.gate G x y True ∧ ¬BoardGate.gate G x y False :=
  BoardGate.activation G x

theorem error_or_depth [Fintype I] (source bad deep : Finset (I → Bool))
    (change : (I → Bool) → (I → Bool)) (ball : Finset (Finset I))
    (edits : ∀ x ∈ source, Traffic.delta x (change x) ∈ ball)
    (out : ∀ x ∈ source, change x ∈ bad ∨ change x ∈ deep) :
    source.card ≤ (bad.card + deep.card) * ball.card :=
  Traffic.volume source bad deep change ball edits out

theorem layers_examined (stages : Finset I) (active probes : I → ℕ)
    (R m U : ℕ) (charge : ∀ i ∈ stages, R ≤ probes i ∨ m ≤ active i)
    (cost : ∀ i ∈ stages, active i * U ≤ probes i) :
    stages.card * min R (m*U) ≤ ∑ i ∈ stages, probes i :=
  Traffic.total_work stages active probes R m U charge cost

theorem connected_charge [DecidableEq I] (adj : I → Finset I) (T Z A Q : Finset I)
    (root : Z ⊆ A) (inc : Z ⊆ Q)
    (opt : ∀ X, Z ⊆ X → Boundary.fee adj T Q ≤ Boundary.fee adj T X) :
    Boundary.fee adj T (A ∪ Q) ≤ Boundary.fee adj T A ∧
    (Boundary.border adj (A ∪ Q)).card ≤ (Boundary.border adj A).card :=
  Boundary.dominate root inc opt

theorem spent_boundary [DecidableEq I] (adj : I → Finset I) (X A Q : Finset I)
    (inc : A ⊆ Q) (sep : Boundary.border adj A ⊆ X) :
    (X \ (Q ∪ Boundary.border adj Q)).card + (Boundary.border adj A).card ≤ X.card :=
  Boundary.spent inc sep

theorem bounded_traces [DecidableEq I] (pool : Finset (Finset I))
    (marks : Finset I) (b j : ℕ) (bound : pool.card ≤ (2*b+j).choose b)
    (price : ∀ q ∈ pool, (q ∩ marks).card ≤ b+j) :
    (Thinning.listed pool marks j).card ≤ (2*b+j).choose b * (b+j).choose b :=
  Thinning.length bound price

theorem late_entry [DecidableEq I] (W : ℕ → Finset I) (n J y : ℕ)
    (pool : ℕ → Finset (Finset I))
    (shrink : ∀ i < n, W n ⊆ W i)
    (step : ∀ i < n, (W i \ W (i+1)).card ≤ 1)
    (a : Finset I) (high : J < (a ∩ W 0).card)
    (low : (a ∩ W n).card < y) (hy : y ≤ J)
    (cover : ∀ i < n, (a ∩ W i).card = J → ∃ q ∈ pool i, a ⊆ q) :
    ∃ i < n, 0 < i ∧ ∃ s ∈ Thinning.listed (pool i) (W i) J, (s ∩ W n).card < y :=
  Thinning.late pool shrink step a high low hy cover

theorem inserted_costs (v added : ℕ → ℕ) (n : ℕ)
    (step : ∀ t < n, ∃ a b, a+b = 2*v t ∧ v (t+1) = min a b + added t) :
    v n ≤ v 0 + ∑ t ∈ range n, added t :=
  Thinning.paid v added n step

theorem zero_counts (a : CubeTree.Tree I) (b : CubeTree.Tree J) :
    Direction.count false (Serial.combine a b) =
      Direction.count false a * Direction.count false b :=
  Serial.zeros a b

theorem serial_price (P : Cone.Partial I) (Q : Cone.Partial J)
    (hp : Slot.fits P) (hq : Slot.fits Q) :
    ∃ t, Serial.models P Q t ∧
      Direction.count false t = Direction.price false P * Direction.price false Q ∧
      ∀ u, Serial.models P Q u → Direction.count false t ≤ Direction.count false u :=
  Serial.optimal hp hq

theorem crossing_count (n : ℕ) (f : DownCut.Paint n) (h : DownCut.down n f) :
    2*DownCut.mass false n f * DownCut.mass true n f ≤ 2^n * DownCut.edges n f :=
  DownCut.cut n f h

theorem adaptive_event [DecidableEq I] (L : List I) (clean : L.Nodup) (seed : I → Bool)
    {F : (I → Bool) → ℚ} (mono : Monotone F)
    (legal : I → J → J → J → Prop)
    (t : I → J → J → J → ℚ) (p : I → J → ℚ)
    (rates : ∀ i x, 0 ≤ p i x ∧ p i x ≤ 1)
    (bellman : ∀ i x a b, legal i x a b →
      0 ≤ t i x a b ∧ t i x a b ≤ 1 ∧ p i x ≤ Race.mix (t i x a b) (p i a) (p i b))
    (endPay : (I → J) → ℚ)
    (finish : ∀ z, Race.box (fun i => p i (z i)) F L seed ≤ endPay z)
    (tree : Interleave.Protocol I J) (z : I → J) (ok : Interleave.Allowed legal tree z) :
    Race.box (fun i => p i (z i)) F L seed ≤ Race.value t endPay tree z :=
  Race.adaptive L clean seed mono legal t p rates bellman endPay finish tree z ok

section
open CubeTree.Lookahead

theorem gainAtLeaves (t : Lookahead.Experiment) :
    gap (fun x => x^2) t.left t.right ≤
      t.av (gap (fun x => x^2)) :=
  t.acrossLeaves _ quadraticConvex

theorem moreValue (t : Lookahead.Experiment) (after longer : ℚ)
    (beforeBit : t.withBit (fun x => x^2) ≤ after)
    (lastBit : t.withBit (fun x => x^2) ≤ longer) :
    t.score (fun x => x^2) - (Lookahead.mid t.left t.right)^2 ≤
      after - Lookahead.mid (t.left^2) (t.right^2) :=
  (t.reserve _ quadraticConvex after longer beforeBit lastBit).1

theorem localCharge (a b d x y g e : ℚ)
    (cap : g ≤ b-a) (near : b ≤ d+e) :
    g-e-(y-x) ≤ (d-y)-(a-x) :=
  Lookahead.weakTest a b d x y g e cap near

theorem globalCharge (t : Telescope.Plan) (legal : t.valid) :
    t.start + t.spent ≤ t.loss + t.ending :=
  t.stopped legal

theorem maximumAtHorizon {X : Type} (l r : X → X) (v : X → ℚ)
    (m : X → ℕ) (hl : ∀ y, 0 < m y → m (l y) + 1 = m y)
    (hr : ∀ y, 0 < m y → m (r y) + 1 = m y)
    (h : ℕ) (a : ∀ y, h < m y → v y ≤ Forecast.step l r v y)
    (b : ∀ y, 0 < m y → m y ≤ h → Forecast.step l r v y ≤ v y)
    (k : ℕ) (x : X) (eq : m x = h+k) :
    Forecast.best l r v (h+k) x = Forecast.fixed l r v k x :=
  Forecast.peak l r v m hl hr h a b k x eq

theorem avoidCost {q f loss c r w : ℚ} (c0 : 0 < c) (r0 : 0 ≤ r)
    (w0 : 0 < w) (q0 : 0 ≤ q) (width : 2560*r ≤ w*c)
    (paid : c*f ≤ 40*r*loss) (cap : w*loss ≤ 8*q) :
    8*f ≤ q :=
  Lookahead.frequency q f loss c r w c0 r0 w0 q0 width paid cap

theorem saveRoot {a b old next score B G t : ℚ}
    (prior : Lookahead.mid a b ≤ old) (keep : next ≤ min a b)
    (extra : score ≤ next-G+B) (delta : B+t < G) :
    score + t < old :=
  Lookahead.reroot prior keep extra delta
end

theorem logicalCharge {I J : Type} [Fintype I] [DecidableEq I]
    (Q : Cone.Partial I) (F : I → Cone.Partial J) (t : CubeTree.Tree (I × J))
    (ok : Slot.raw Q F t) (adm : ∀ i, Slot.fits (F i)) (live : ∀ i, 0 < Slot.v (F i)) :
    ∃ q : CubeTree.Tree I, Cone.agrees Q q ∧
      WeightedCherry.charge (fun i => Slot.v (F i)) q ≤ t.cherries :=
  WeightedCherry.separator Q F t ok adm live

theorem depthPayment {I : Type}
    (W : I → ℕ) (t : CubeTree.Tree I) (X : Finset (I → Bool))
    (d e P v : ℕ) (inj : Set.InjOn (fun x => t.address x) ↑X)
    (many : 2^d ≤ X.card) (bill : ∀ x ∈ X, P ≤ WeightedCherry.price W x t)
    (short : WeightedCherry.height t ≤ 2*d+e) (paid : WeightedCherry.charge W t ≤ v)
    (live : 0 < v) : 2^d * P ≤ (2*d+e+1)*v :=
  WeightedCherry.separated W t X d e P v inj many bill short paid live

theorem tripleFromFailure {I : Type} [DecidableEq I]
    {ind : Finset I → Prop} (down : Augment.Down ind)
    (A B : Finset I) (a : ind A) (b : ind B) (lt : A.card < B.card)
    (no : Augment.Stuck ind A B) : Augment.Triple ind :=
  Augment.obstruction down A B a b lt no

theorem keepEverySlot {I : Type} [DecidableEq I] {ind : Finset I → Prop}
    (down : Augment.Down ind) (ex : Augment.Exchange ind)
    {E C X : Finset I} {r : ℕ} (live : Augment.NoColoop ind E r) (ok : ind X)
    (fits : X.card ≤ r) (maximal : ∀ i ∈ C \ X, ¬ind (insert i X)) :
    Augment.NoColoop (fun Z => ind (X ∪ Z)) (E \ C) (r-X.card) :=
  Augment.all_survive down ex live ok fits maximal

theorem basesBetween {I : Type} [DecidableEq I] {ind : Finset I → Prop}
    (down : Augment.Down ind) (ex : Augment.Exchange ind)
    {A B : Finset I} (a : ind A) (b : ind B) (eq : A.card = B.card)
    {F : Finset (Finset I)} (allB : ∀ X, A ∩ B ⊆ X → X ⊆ A ∪ B →
      ind X → X.card = B.card → X ∈ F) :
    2^(A \ B).card ≤ F.card :=
  Augment.many_bases down ex a b eq allB

theorem restrictedRadius {d e P v k : ℕ}
    (price : 2^d * P ≤ (2*d+e+1)*v)
    (next : v < 2^(k+1)*P) : d ≤ 2*k+e+5 :=
  MatroidFee.radius price next

theorem endCharge {t b d e k P v : ℕ}
    (radiusBound : d ≤ 2*k+e+5)
    (forced : 2^b*P ≤ 2^(2*d+e+1)*v)
    (next : v < 2^(k+1)*P)
    (plan : t ≤ b+2*d+e+1) : t ≤ 9*k+6*e+22 :=
  MatroidFee.unexpected radiusBound forced next plan

theorem accumulatedFee {P v k e t a : ℕ} (low : 2^k*P ≤ v)
    (toll : t ≤ 9*k+6*e+22)
    (paid : 2^(a+128*e) ≤ P^288) (gap : 1 ≤ k ∨ 2 ≤ e) :
    2^(a+t+192) ≤ v^288 :=
  @MatroidFee.compose P v k e t a low toll paid gap

theorem largePayment {u w a t : ℕ} (toll : t ≤ 28)
    (paid : 2^(a+192) ≤ u^32) (twice : 2*u ≤ w) :
    2^(a+t+192) ≤ w^32 :=
  @MatroidFee.one_child u w a t toll paid twice

theorem lossOfData {e f k j : ℕ} (sub : e ≤ f)
    {P T v : ℕ} (price : 2^(f-e)*P ≤ T)
    (low : 2^j*T ≤ v) (next : v < 2^(k+1)*P) :
    f+j ≤ e+k :=
  MatroidFee.shrink sub price low next

theorem omittedControls {k j e m t : ℕ} (lost : j+m ≤ k)
    (paid : t ≤ 9*j+6*(e+m)+22) : t ≤ 9*k+6*e+22 :=
  MatroidFee.extra_slots lost paid

theorem localAllowance {a k e c t b P v : ℕ}
    (cost : c ≤ a*(1+e+k)) (trial : t ≤ 9*k+6*e+22)
    (gap : 1 ≤ k ∨ 2 ≤ e) (low : 2^k*P ≤ v)
    (children : 2^(b+4*(32+2*a)*e) ≤ P^(9*(32+2*a))) :
    2^(b+t+c+1+6*(32+2*a)) ≤ v^(9*(32+2*a)) :=
  @MatroidFee.local_bound a k e c t b P v cost trial gap low children

theorem exceptionalControl {a t c b u w : ℕ} (cap : c ≤ a*2) (toll : t ≤ 28)
    (child : 2^(b+6*(32+2*a)) ≤ u^(32+2*a)) (gain : 2*u ≤ w) :
    2^(b+(t+c)+6*(32+2*a)) ≤ w^(32+2*a) :=
  @MatroidFee.dominant a t c b u w cap toll child gain

theorem earlyIntersection [DecidableEq I] {f : Finset I → Prop}
    {J U W a b p : Finset I} {L R : Finset I → Prop}
    (sub : W ⊆ U) (outside : Disjoint p U)
    (left : Disjoint a W) (right : Disjoint b W)
    (split : ∀ i ∈ U, i ∉ W → (i ∈ a ↔ i ∉ b))
    (lo : ∀ X ⊆ W, f (p ∪ a ∪ X) ↔ L X)
    (hi : ∀ X ⊆ W, f (p ∪ b ∪ X) ↔ R X)
    (meets : ¬ Disjoint J U) (avoid : ¬ Orient.Both f J W L R) :
    ¬ Disjoint J W :=
  Orient.hit sub outside left right split lo hi meets avoid

theorem lowerCenter [DecidableEq I] {i : I} {Y V X : Finset I}
    (off : i ∉ Y) (inc : V ⊆ Y) (rest : (Y \ V).Nonempty) (word : X ⊆ insert i V) :
    Orient.center i Y X ↔ i ∈ X ∧ (V ∩ X).Nonempty :=
  Orient.lowRim off inc rest word

theorem upperCenter [DecidableEq I] {i : I} {Y V X : Finset I}
    (off : i ∉ Y) (inc : V ⊆ Y) (rest : (Y \ V).Nonempty) :
    Orient.center i Y ((Y \ V) ∪ X) ↔ i ∈ X ∨ V ⊆ X :=
  Orient.highRim off inc rest

theorem firstLayer [DecidableEq I] {A B P S X : Finset I} {r t : ℕ}
    (dec : A = P ∪ S) (ps : Disjoint P S) (px : Disjoint P X)
    (off : Disjoint P B) (ne : P.Nonempty) (rank : r = P.card + t) :
    Orient.changed r A B (P ∪ X) ↔ t ≤ X.card ∧ X ≠ S :=
  Orient.missing dec ps px off ne rank

theorem secondLayer [DecidableEq I] {A B P S X : Finset I} {r t : ℕ}
    (dec : B = P ∪ S) (ps : Disjoint P S) (px : Disjoint P X)
    (off : Disjoint P A) (ne : P.Nonempty) (rank : r = P.card + (t+1)) :
    Orient.changed r A B (P ∪ X) ↔ t+1 ≤ X.card ∨ X = S :=
  Orient.extra dec ps px off ne rank

theorem oddOrder [DecidableEq I] {E A B : Finset I} {r : ℕ} (a : A ⊆ E) (b : B ⊆ E)
    (apart : ∀ i ∈ E, i ∈ A ↔ i ∉ B) (na : A.card = r) (nb : B.card + 1 = r) :
    E.card + 1 = 2*r :=
  Orient.order a b apart na nb

theorem parallelWitness (B : Finset I → Prop) (E : Finset I) (r : ℕ) (i : I)
    (gap : ∃ A ⊆ E, A.card = r ∧ ¬ B A)
    (del : ∀ A ⊆ E, A.card = r → i ∉ A → B A)
    (con : ∀ A ⊆ E, A.card = r → i ∈ A →
       (∀ j ∈ A, j ≠ i → Orient.Together B i j) → B A) :
    ∃ j ∈ E, j ≠ i ∧ ¬ Orient.Together B i j :=
  Orient.partner B E r i gap del con

theorem threeSwitches [DecidableEq I] (E T U A B : Finset I) (large : 7 ≤ E.card)
    (cover : E ⊆ (T ∪ U) ∪ (A ∪ B)) (t : T.card ≤ 2) (u : U.card ≤ 2)
    (align : 2 ≤ T.card ∨ 2 ≤ U.card →
      ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ A ∪ B, x ≠ a → x ≠ b → False) :
    3 ≤ A.card ∨ 3 ≤ B.card :=
  Orient.sameType E T U A B large cover t u align

theorem missingBase [DecidableEq I] (B : Finset I) :
    Augment.Exchange (Orient.punctured B) :=
  Orient.puncturedExchange B

theorem rimWithLoop [DecidableEq I] (Y : Finset I) :
    Augment.Exchange (Orient.rimInd Y) :=
  Orient.rimExchange Y

theorem positionCount {N : ℕ → ℕ} (root : N 0 ≤ 1)
    (branch : ∀ p, N (p+1) ≤ 6*N p + 6*Orient.tailCount N p) (p : ℕ) :
    N p ≤ 8^p ∧ 6*Orient.tailCount N p ≤ 8^p :=
  Orient.histories root branch p

theorem costAtFirstSuccess [DecidableEq I] (J K S X : Finset I)
    (price q h : I → ℕ) (b cost top : ℕ) (part : K ⊆ J) (survive : S \ J ⊆ X)
    (remaining : Disjoint S K) (base : 1 ≤ b)
    (paid : cost ≤ b * ∑ i ∈ K, price i)
    (cap : ∀ i, h i ≤ price i) (prior : ∀ i, h i ≤ b * q i)
    (budget : (∑ i ∈ X, q i) ≤ top) :
    cost + (∑ i ∈ S, h i) ≤ b * ((∑ i ∈ J, price i) + top) :=
  Orient.early J K S X price q h b cost top part survive remaining base paid cap prior budget

theorem allSlots {n a l : ℕ} (big : n ≤ a*(1+l)) (log : 1 ≤ l) :
    n ≤ 9*(32+2*a)*l :=
  @Orient.room n a l big log

theorem gridOrder {x y : I × I → Prop} {a b : Bool}
    (inc : ∀ u, x u → y u) (le : a ≤ b) :
    GridSwitch.test a x → GridSwitch.test b y :=
  GridSwitch.increasing inc le

theorem gridPrice [Fintype I] [DecidableEq I] (J : Finset (I × I))
    (no : GridSwitch.Clean (univ \ J)) :
    Fintype.card I ^ 2 ≤ J.card + Fintype.card I :=
  GridSwitch.price J no

theorem sameState (s : Finset I) (w p : I → ℚ)
    (weight : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (p i - (p i)^2)) ≤
        ∑ i ∈ s, w i * min (p i) (1 - p i) :=
  Width.risk s w p weight

theorem earlyVariance (s : Finset I) (w p : I → ℚ) (v : ℚ)
    (unit : (∑ i ∈ s, w i) = 1) (mean : (∑ i ∈ s, w i*p i) = v) :
    (∑ i ∈ s, w i * (p i)^2) = v^2 + ∑ i ∈ s, w i * (p i-v)^2 :=
  Width.second s w p v unit mean

theorem stateCap (s : Finset I) (p q r : I → ℚ)
    {a b info : ℚ} (p0 : ∀ i ∈ s, 0 ≤ p i) (q0 : ∀ i ∈ s, 0 ≤ q i)
    (r0 : ∀ i ∈ s, 0 ≤ r i) (pa : ∀ i ∈ s, p i ≤ a)
    (qb : ∀ i ∈ s, q i ≤ b) (b0 : 0 ≤ b) (cap : (∑ i ∈ s, r i) ≤ info) :
    (∑ i ∈ s, q i*((p i)^2+r i)) ≤ a*(∑ i ∈ s, q i*p i)+b*info :=
  Width.repeated s p q r p0 q0 r0 pa qb b0 cap

theorem edgeCut {all x y z : ℕ} (count : all ≤ x+y+z)
    (left : 4*x ≤ all) (right : 4*y ≤ all) : all ≤ 2*z :=
  Width.cut count left right

theorem readerRisk {nu p q mass widthCost joint marginal risk total : ℚ}
    (pos : 0 < nu) (tiny : nu ≤ 1/64)
    (early : p ≤ 1/16) (late : q ≤ 1/16)
    (states : widthCost ≤ nu/2)
    (hit : nu - nu^2/2 ≤ marginal)
    (both : joint ≤ nu*p + widthCost + nu^2 + nu*q)
    (coupled : marginal - joint ≤ risk)
    (pinned : 1/16 ≤ mass)
    (transfer : mass * risk ≤ total) :
    nu/64 < total :=
  Width.contradiction pos tiny early late states hit both coupled pinned transfer

theorem ruleControls [DecidableEq I] {f g : Rule.Word I → Prop} {U D : Finset I}
    (data : Rule.Word I → Finset I) (off : Disjoint U D)
    (live : ∀ i ∈ D, Rule.Live g i)
    (sections : ∀ x u v, Rule.Agree U u x → Rule.Agree U v x →
       Rule.Agree (data x) u v → (f u ↔ f v))
    (maximal : ∀ x, D ⊆ data x → data x = D)
    {i : I} (h : Rule.Live (Rule.Matches f g D) i) : i ∈ U :=
  Rule.controller data off live sections maximal h

theorem ruleCorners [DecidableEq I] {f g : Rule.Word I → Prop}
    {D : Finset I} {a b x : Rule.Word I}
    (mono : ∀ u v : Rule.Word I, (∀ i, u i ≤ v i) → f u → f v)
    (lo : Rule.Matches f g D a) (hi : Rule.Matches f g D b)
    (inside : ∀ i ∉ D, a i ≤ x i ∧ x i ≤ b i) : Rule.Matches f g D x :=
  Rule.force mono lo hi inside

theorem ruleDraws (R : Finset I) (draws : Finset J) (p : J → ℕ)
    (win : I → J → Prop) [∀ i j, Decidable (win i j)]
    (one : ∀ i ∈ R, ∀ k ∈ R, ∀ j ∈ draws, win i j → win k j → i=k)
    (price : ℕ) (low : ∀ i ∈ R, price ≤ ∑ j ∈ draws, if win i j then p j else 0) :
    R.card*price ≤ ∑ j ∈ draws, p j :=
  Rule.events R draws p win one price low

theorem ruleCalls {N : ℕ → ℕ} {b : ℕ} (one : N 0 ≤ 1)
    (tree : ∀ n, N (n+1) ≤ SearchCount.prior N b (n+1)) (p : ℕ) :
    N p + SearchCount.prior N b p ≤ (2*b)^p :=
  SearchCount.histories one tree p

theorem ruleLeaves {w c p b n : ℕ} (h : b ≤ c) (a : c ≤ p)
    (s : n ≤ 2^(w+(p-c))) : 2^b * n ≤ 2^(w+p) :=
  SearchCount.copies h a s

theorem pivotChanges (a : ℕ → ℕ) (n : ℕ)
    (ok : ∀ j < n, a j ≤ a (j+1)+1 ∧ a (j+1) ≤ a j+1) :
    Pivot.count a Pivot.jump n + a n =
      a 0 + 2 * Pivot.count a Pivot.depart n + 2 * Pivot.count a Pivot.outward n :=
  Pivot.tally a n ok

theorem manyReturns {t u start births away changes finish clean : ℕ}
    (big : 1024 ≤ t) (few : 1024*u ≤ t)
    (initial : 256*start ≤ t + 256*u + 256) (flips : t ≤ 8*changes)
    (exceptions : away ≤ u)
    (id : changes+finish = start + 2*births + 2*away)
    (lost : births ≤ clean + u + 1) : t ≤ 32*clean :=
  Pivot.completions big few initial flips exceptions id lost

theorem leaveCenter (a : ℕ → ℕ) (m : ℕ)
    (dec : ∀ j < m, a (j+1) ≤ a j ∧ (2 ≤ a j → a (j+1) < a j)) :
    a m ≤ 1 ∨ m + a m ≤ a 0 :=
  Pivot.clearBand a m dec

theorem pairResidues {x y a b n m : ℤ} (ne : x ≠ y) (pn : 0 < n) (pm : 0 < m)
    (first : n ∣ (y-x)-(b-a)) (second : m ∣ (y^2-x^2)-(b^2-a^2))
    (ab : -n < 2*(y-x) ∧ 2*(y-x) < n) (cd : -n < 2*(b-a) ∧ 2*(b-a) < n)
    (ef : -m < 2*(y^2-x^2) ∧ 2*(y^2-x^2) < m)
    (gh : -m < 2*(b^2-a^2) ∧ 2*(b^2-a^2) < m) :
    x=a ∧ y=b :=
  Colour.fromResidues ne pn pm first second ab cd ef gh

theorem distinctLinks (E : Finset I) (V : Finset J) (x y : I → J)
    (inside : ∀ i ∈ E, x i ∈ V ∧ y i ∈ V)
    (unique : ∀ i ∈ E, ∀ j ∈ E, x i = x j → y i = y j → i = j) :
    E.card ≤ V.card^2 :=
  Colour.many E V x y inside unique

theorem overlapCost [DecidableEq I] (epochs : Finset J)
    (block : Finset I) (layout used : J → Finset I)
    {L : ℕ} (step : ∀ j ∈ epochs, used j ⊆ block ∩ layout j)
    (bound : ∀ j ∈ epochs, (block ∩ layout j).card ≤ L) :
    (epochs.biUnion used).card ≤ epochs.card * L :=
  Pivot.interference epochs block layout used step bound

theorem accumulatedCost [DecidableEq I] (colors : Finset J) (used : Finset I)
    (blocks : J → Finset I) {b d : ℕ} (count : b ≤ colors.card)
    (paid : ∀ j ∈ colors, d ≤ (blocks j).card)
    (inside : ∀ j ∈ colors, blocks j ⊆ used)
    (few : ∀ i ∈ colors, ∀ j ∈ colors, i ≠ j → Disjoint (blocks i) (blocks j)) :
    b*d ≤ used.card :=
  Pivot.totalChildren colors used blocks count paid inside few

theorem enoughWords {M B g z : ℕ} (many : 3*M ≤ 4*g)
    (growth : 3*M ≤ B) (positive : 0 < M)
    (cycles : g * (B/M) ≤ z) : B ≤ 2*z :=
  Pivot.middleMass many growth positive cycles

theorem exponentMargin {h : ℕ} (start : 152 ≤ h) :
    1063*h+20 < 7*h^2 :=
  Pivot.margin start

theorem threeSignals {K : Type} (s : Finset I) (t : Finset J) (u : Finset K)
    (p f : I → ℚ) (q g : J → ℚ) (r h : K → ℚ)
    (a : (∑ i ∈ s, p i) = 1) (b : (∑ j ∈ t, q j) = 1) (c : (∑ k ∈ u, r k) = 1)
    (y : (∑ j ∈ t, q j*g j) = 0) (z : (∑ k ∈ u, r k*h k) = 0) :
    (∑ i ∈ s, p i * ∑ j ∈ t, q j * ∑ k ∈ u, r k*(Amplify.maj (f i) (g j) (h k))^2) =
      ((∑ i ∈ s, p i*(f i)^2) + (∑ j ∈ t, q j*(g j)^2) +
       (∑ k ∈ u, r k*(h k)^2) +
       (∑ i ∈ s, p i*(f i)^2) * (∑ j ∈ t, q j*(g j)^2) * (∑ k ∈ u, r k*(h k)^2))/4 :=
  Amplify.combine s t u p f q g r h a b c y z

theorem powerGap {v : ℚ} (h : 1/2 ≤ v) (b : v ≤ 1) :
    19*(1-v) ≤ 16*(1-Amplify.iter v) :=
  Amplify.amplify h b

theorem smallMoment {v : ℚ} (h : 0 ≤ v) (b : v ≤ 1/2) :
    16*Amplify.iter v ≤ 13*v :=
  Amplify.contract h b

theorem errorFloor {rho v acc err : ℚ} (positive : 0 ≤ rho)
    (mom : v ≤ rho^2) (corr : acc^2 ≤ v)
    (gain : 1-2*err ≤ acc) : (1-rho)/2 ≤ err :=
  Amplify.error positive mom corr gain

section
open Rule Marker

theorem forcingControl [DecidableEq I]
    {C P Q K L U V T : Finset I} {a : ℕ} {x y : Word I}
    (f g h : Word I → Prop) (S : Word I → Finset I)
    (offP : Disjoint C P) (offQ : Disjoint C Q)
    (activeP : ∀ i ∈ P, Rule.Live g i) (activeQ : ∀ i ∈ Q, Rule.Live h i)
    (rule : ∀ z u v, Agree C u z → Agree C v z → Agree (S z) u v → (f u ↔ f v))
    (stable : ∀ z u, Agree C u z → S u = S z)
    (fp : Marker.Forces f g P K x) (fq : Marker.Forces f h Q L y)
    (mp : ∀ i ∈ K, ¬ Marker.Forces f g P (K.erase i) x)
    (mq : ∀ i ∈ L, ¬ Marker.Forces f h Q (L.erase i) y)
    (left : ∀ z, P ⊆ S z → S z ⊆ U)
    (right : ∀ z, Q ⊆ S z → S z ⊆ V)
    (big : a < P.card) (far : (U ∩ V).card ≤ a)
    (retained : T ⊆ Marker.Conflict K L x y)
    (amount : T.card = min (a+1) (Marker.Conflict K L x y).card) :
    ∃ i ∈ T, i ∈ C :=
  Marker.hit offP offQ activeP activeQ rule stable fp fq mp mq left right big far
    retained amount

theorem boundedPartners [DecidableEq I] (cloud : Finset I → Finset I)
    {P P0 Q V : Finset I} {a : ℕ} (anti : Antitone cloud)
    (pick : P0 ⊆ P) (enough : a+1 ≤ Q.card)
    (near : a < (cloud P ∩ cloud Q).card)
    (allSmall : ∀ R ⊆ Q, R.card = a+1 → a < (cloud P0 ∩ cloud R).card → R ⊆ V) :
    Q ⊆ V :=
  Marker.nearby cloud anti pick enough near allSmall
end

theorem pairVotes (P : Finset I) (w : I → ℕ)
    (miss received : I → I → ℕ) (D L : ℕ)
    (half : ∀ i ∈ P, 2 * ∑ j ∈ P, miss i j ≤ ∑ j ∈ P, w j)
    (bill : ∀ i ∈ P, ∀ j ∈ P, D * w j ≤ D * miss i j + L * received i j) :
    D * (∑ i ∈ P, w i)^2 ≤ (2*L) * ∑ i ∈ P, w i * ∑ j ∈ P, received i j :=
  Marker.voting P w miss received D L half bill

theorem prefixCount (w hit : ℕ → ℕ) (n L : ℕ)
    (positive : 0 < w 0) (has : 0 < n)
    (order : ∀ i < n, w (i+1) ≤ w i)
    (enough : (∑ i ∈ range n, w i) ≤ L * ∑ i ∈ range n, hit i * w i) :
    ∃ k ≤ n, 0 < k ∧ k ≤ L * ∑ i ∈ range k, hit i :=
  Marker.dense_prefix w hit n L positive has order enough

theorem graphAgreements [DecidableEq I] (R : Finset I) (F : Finset J)
    (agree : J → Finset I) (onlyRows : ∀ p ∈ F, agree p ⊆ R) :
    (∑ p ∈ F, 2^(agree p).card) =
      ∑ T ∈ R.powerset, (F.filter (fun p => T ⊆ agree p)).card :=
  GridTerms.tally R F agree onlyRows

theorem singleSignal (words : Finset I) (g : I → ℕ) :
    (∑ x ∈ words, g x) ≤ (words.filter (fun x => g x = 1)).card +
      ∑ x ∈ words, g x * (g x - 1) :=
  GridTerms.one_winner words g

theorem survivingNodes {early err active N H : ℕ} (big : 0 < N)
    (wrong : early ≤ 256*err) (accurate : 512*err ≤ N)
    (mass : H*N ≤ H*early + N*active) :
    H ≤ 2 * active :=
  GridTerms.early big wrong accurate mass

theorem chargeOnce (s : Finset I) (c W : I → ℚ)
    (mass : ∀ i ∈ s, 0 ≤ c i) (dom : ∀ i ∈ s, (∑ j ∈ s, c j) ≤ W i) :
    (∑ i ∈ s, c i / W i) ≤ 1 :=
  Overlap.once s c W mass dom

theorem weightedFloor (words : Finset I) (m w : I → ℚ) (prob err : ℚ)
    (mass : ∀ i ∈ words, 0 ≤ m i) (pos : ∀ i ∈ words, 0 < w i)
    (live : 0 < ∑ i ∈ words, m i * w i) (nonneg : 0 ≤ prob)
    (chance : prob * (∑ i ∈ words, m i / w i) ≤ err) :
    prob * (∑ i ∈ words, m i)^2 ≤ err * ∑ i ∈ words, m i * w i :=
  Overlap.error words m w prob err mass pos live nonneg chance

section
open CubeTree.Transcript

theorem keepsPrefix [Fintype I] {A B : Type}
    (x y : I → Bool) (f : (I → Bool) → A) (g : (I → Bool) → B)
    (w v : I → ℚ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (first : Safe f x w) (second : Safe g y v) (near : gap w x y < 3/4) :
    Safe (fun t => (f t, g t)) y (fun i => 4*w i + v i) :=
  Transcript.extend x y f g w v hw hv first second near

theorem outsideDirection [Fintype I] [DecidableEq I] {A : Type}
    (f : (I → Bool) → Bool) (t : (I → Bool) → A)
    (x : I → Bool) (w : I → ℚ) (X P N : Finset I) (hw : ∀ i, 0 ≤ w i)
    (safe : Safe t x w)
    (decode : ∀ y z, (∀ i ∈ X, y i = z i) → t y = t z → f y = f z)
    (pos : Packing.Forces f true P) (neg : Packing.Forces f false N)
    (off : ∀ i ∈ X, i ∈ P → i ∉ N) :
    1 ≤ ∑ i ∈ P ∪ N, w i :=
  Transcript.edge_weight f t x w X P N hw safe decode pos neg off

theorem cappedPairs [Fintype I] [DecidableEq I]
    (T : Finset J) (F : J → Finset I) (p : J → I)
    (μ : J → ℚ) (w : I → ℚ) (X : Finset I)
    (nn : ∀ j ∈ T, 0 ≤ μ j) (hw : ∀ i, 0 ≤ w i)
    (hit : ∀ j ∈ T, p j ∉ X → 1 ≤ ∑ i ∈ F j, w i)
    (cap : ∀ i, (∑ j ∈ T, if p j = i then μ j else 0) ≤ 1) :
    (∑ j ∈ T, μ j) ≤ X.card + ∑ i, w i * Packing.load T F μ i :=
  Transcript.heavy_vote T F p μ w X nn hw hit cap

theorem localizedMaximum (d : ℕ) (hd : 0 < d) (A r k v u a : ℚ)
    (ha : 0 < A) (hr : 3/4 ≤ r) (hk : 0 ≤ k) (bound : 9*r*k ≤ 1)
    (growth : v ≤ A*(320*r)^d) (near : A ≤ u) (low : 2/3 ≤ a) :
    v*k^(4*d) < u*a^(4*d) :=
  CubeTree.Locale.exclude d hd A r k v u a ha hr hk bound growth near low

theorem localizedCost (M d F B : ℚ) (hm : 0 ≤ M) (hd : 1 ≤ d)
    (frozen : F ≤ 32*d*M) (single : B ≤ 5*12^2*d^2*M) :
    4*M + F + B ≤ (28*d)^2*M :=
  CubeTree.Locale.new_mass M d F B hm hd frozen single

theorem avoidDeletions [DecidableEq I] (s : Finset I) (q : I → ℚ) (p : ℚ)
    (hp : p ≤ 1) (hq : ∀ i ∈ s, q i ≤ 1)
    (kills : (s.card : ℚ)*p ≤ ∑ i ∈ s, q i) :
    (∏ i ∈ s, (1-q i)) ≤ (1-p)^s.card :=
  Deletion.avoid s q p hp hq kills

theorem freshOne (w N : ℚ) (L : ℕ) (hw : 2 ≤ w) (ll : 0 < L)
    (room : w^2 + L < N) :
    (1-1/(w-1))^L < (1-1/w)^L * (1-(L:ℚ)/N) :=
  Tribes.fresh w N L hw ll room

theorem freshZero (w N : ℚ) (L : ℕ) (hw : 2 ≤ w) (ll : 0 < L)
    (room : w^2 + L < N) :
    (1-1/w)^L < (1-w/(N-L+1))^L :=
  Tribes.fresh_zero w N L hw ll room

theorem clippedMovement (r x y a : ℚ) (cap : a ≤ 1)
    (increase : a ≤ y-x) (middle : (-r ≤ x ∧ x ≤ r) ∨ (-r ≤ y ∧ y ≤ r)) :
    a ≤ Scaling.clipped r y - Scaling.clipped r x :=
  Scaling.gain r x y a cap increase middle

theorem scaleMass [Fintype I] [Fintype J] (a : I → ℚ) (b : I → J → ℚ)
    (share : ∀ i, ∑ j, b i j = 1)
    (cap : ∀ j, (∑ i, b i j * a i) ≤ 4 * Fintype.card J) :
    (∑ i, a i) ≤ 4 * (Fintype.card J : ℚ)^2 :=
  Scaling.allocation a b share cap

theorem scaleHits (a c : I → ℚ) (S : Finset I) (nn : ∀ i, 0 ≤ a i)
    (pay : ∀ i, min 1 (c i) ≤ a i)
    (movement : 1 ≤ ∑ i ∈ S, c i) : 1 ≤ ∑ i ∈ S, a i :=
  Scaling.endpoint a c S nn pay movement

theorem scaleChance [Fintype J] [Nonempty J] (u v r : J → ℚ)
    (margin : ∀ j, r j < 1)
    (integral : ∀ j, 4 * (Fintype.card J : ℚ) * u j ≤ v j)
    (range : ∀ j, v j ≤ 2*(1+r j)) :
    (∑ j, u j) < 1 :=
  Scaling.union_bound u v r margin integral range

end

section

theorem rowLoss (D p S V L A : ℚ) (pp : 0 < p)
    (density : 4*D^2*p = 1)
    (loss : L ≤ 2*p*D^2*V + 2*p^2*D^2*S)
    (survive : p*S ≤ L + 2*D*A) :
    S ≤ 16*D^3*A + 4*D^2*V :=
  GuardWeight.weighted pp density loss survive

theorem rowCharges [Fintype I] [Fintype J]
    (H : J → Finset I) (u : I → ℚ) (bill : J → ℚ) (D : ℚ)
    (nn : ∀ i, 0 ≤ u i)
    (cap : ∀ i, (∑ j, if i ∈ H j then (1:ℚ) else 0) ≤ D)
    (paid : ∀ j, bill j ≤ 2 * ∑ i ∈ H j, u i) :
    (∑ j, bill j) ≤ 2*D * ∑ i, u i :=
  GuardWeight.charges H u bill D nn cap paid

theorem retireVotes (D m r t a : ℚ) (one : 1 ≤ D)
    (probes : 0 ≤ t) (start : m ≤ r+2*D^2*t)
    (retire : 128*D^3*a ≤ 2*D*(m+D*t)) :
    16*D^2*(4*a-t) ≤ r-13*D^2*t :=
  GuardFee.votes one probes start retire

theorem mixedFees (s t w q k a b : ℚ) (large : 8*t ≤ s)
    (t1 : 1 ≤ t) (room : 1 ≤ q) (someCall : 1 ≤ k)
    (extra : 2 ≤ q ∨ 2 ≤ k)
    (children : a ≤ 16*s*w-4*s*k) (paid : b ≤ t*(q+k)) :
    a+b+4 ≤ GuardFee.target s (w+q) 0 :=
  GuardFee.many large t1 room someCall extra children paid

theorem oneFee (s r a b x y : ℚ) (pos : 0 ≤ s)
    (gain : x+1 ≤ y) (child : a ≤ GuardFee.target s r x)
    (paid : b ≤ s) :
    a+b ≤ GuardFee.target s r y :=
  GuardFee.tag pos gain child paid

theorem replayPins (initial old drop mistakes new errors K : ℕ)
    (few : drop ≤ initial) (size : new+drop = old+initial)
    (once : errors ≤ mistakes+1)
    (bound : 4*mistakes ≤ K+old) :
    4*errors ≤ K+4+new :=
  GuardFee.replay few size once bound

theorem expandCopies (n d count : ℕ) (small : d ≤ n)
    (volume : count * 2^(n-d) ≤ 2^n) :
    count ≤ 2^d :=
  GuardFee.copies small volume

theorem exchangeWeight (S : Finset I) (x y : I) (w : I → ℚ)
    (hx : x ∈ S) (hy : y ∉ S) :
    (∏ i ∈ S, w i) * w y = (∏ i ∈ insert y (S.erase x), w i) * w x :=
  GroupOrder.weight S x y w hx hy

theorem dataExceptions (T X : Finset I) (p v : I → ℚ) (w : ℚ)
    (sub : X ⊆ T) (nn : ∀ i ∈ T, 0 ≤ p i) (vv : ∀ i ∈ T, 0 ≤ v i)
    (either : ∀ i ∈ X, w ≤ 1024*p i ∨ w ≤ 16*v i) :
    X.card*w ≤ 1024*(∑ i ∈ T, p i)+16*(∑ i ∈ T, v i) :=
  GroupOrder.exceptional T X p v w sub nn vv either

theorem dataTail (err stop rare : ℚ)
    (loss : 1/32 ≤ err + stop + rare) (good : err ≤ 1/128) (small : rare ≤ 1/128) :
    1/64 ≤ stop :=
  GroupOrder.tail loss good small

theorem dataDepth (U T L : ℕ) (ht : T ≤ U) (mass : 2^U ≤ 64 * L * 2^(U-T)) :
    2^T ≤ 64*L :=
  GroupOrder.leaves ht mass

end

section

theorem privateColumns (R : J → I → Prop) (F : Set I) :
    (∃ M, F ⊆ M ∧ MarkSearch.valid R M) ↔ ∃ P, MarkSearch.cells R F P :=
  MarkSearch.existence R F

theorem keepMarks {U V : Type} (R : J → I → Prop) (M : Set I)
    (Q : U → V → Prop) (N : Set V) (e : U → J)
    (nonempty : ∀ u, MarkSearch.active Q N u → MarkSearch.active R M (e u))
    (traces : ∀ u v, MarkSearch.same R M (e u) (e v) ↔ MarkSearch.same Q N u v)
    (shape : ∀ i ∈ M, (∀ u v, R (e u) i ↔ R (e v) i) ∨
                         ∃ p ∈ N, ∀ u, R (e u) i ↔ Q u p)
    (ok : MarkSearch.valid R M) : MarkSearch.valid Q N :=
  MarkSearch.transfer R M Q N e nonempty traces shape ok

theorem necessaryLow (R : J → Finset I → Prop) (V : Finset I)
    (minimal : ∀ i ∈ V, ¬ GatePath.enables R (V.erase i))
    (i : I) (hi : i ∈ V) :
    ∃ j, ∀ u, R j u → u ⊆ V → i ∈ u :=
  GatePath.mandatory R V minimal i hi

theorem allOn [Fintype I] (R : J → Finset I → Prop)
    (ok : GatePath.enables R univ) (minimal : ∀ i, ¬ GatePath.enables R (univ.erase i))
    (x : I → Bool) :
    GatePath.enables R (GatePath.ones x) ↔ x = fun _ => true :=
  GatePath.all_ones R ok minimal x

theorem paidPath [Fintype I] [Fintype J] (t : CubeTree.Tree I) (R : J → Finset I → Prop)
    (mark : J → I) (ok : GatePath.enables R univ)
    (minimal : ∀ i, ¬ GatePath.enables R (univ.erase i))
    (own : ∀ j k, k ≠ j → ∀ u, R k u → mark j ∉ u)
    (correct : ∀ x, t.eval x = true ↔ ∃ j u, R j u ∧ u ⊆ GatePath.ones x) :
    ∃ x, PrivateMarks.asked x t = univ :=
  GatePath.all_queries t R mark ok minimal own correct

theorem afterRound (r old new : ℕ) (less : new ≤ old) :
    r - old ≤ r - new :=
  GatePath.rounds r old new less

theorem canonicalCount (D k m : ℕ) (first : m+1 ≤ D) (drops : 2*k+1 ≤ m) :
    k+1 ≤ D/2 :=
  GatePath.passages D k m first drops

theorem reactToFlip [Fintype I] (f : (I → Bool) → ℤ) (i : I)
    (same : ∀ x, f (toggle i x) = f x) : PrivateMarks.top f = 0 :=
  PrivateMarks.missing f i same

theorem productCost [Fintype I] (A : Finset J) (f : J → (I → Bool) → ℤ) (mark : J → I)
    (own : ∀ j ∈ A, ∀ k ∈ A, k ≠ j → ∀ x, f k (toggle (mark j) x) = f k x)
    (p : (I → Bool) → ℤ)
    (free : ∀ j ∈ A, ∀ x, p (toggle (mark j) x) = p x) :
    PrivateMarks.top (fun x => p x * ∏ j ∈ A, (1 - f j x)) =
      (-1 : ℤ)^A.card * PrivateMarks.top (fun x => p x * ∏ j ∈ A, f j x) :=
  PrivateMarks.expand A f mark own p free

theorem fullPath [Fintype I] (t : CubeTree.Tree I) (R : Finset I) (p : (I → Bool) → ℤ)
    (free : ∀ i ∈ R, ∀ x, p (toggle i x) = p x)
    (live : PrivateMarks.top (fun x => p x * PrivateMarks.misses t x) ≠ 0) :
    ∃ x, p x ≠ 0 ∧ R ⊆ PrivateMarks.asked x t :=
  PrivateMarks.path t R p free live

end

section

theorem unmerged (F : Finset I → Prop) (i : I) (P Q : Finset I)
    (anti : ∀ a b, F a → F b → a ⊆ b → a = b)
    (p : F P) (q : F Q) (same : P.erase i = Q.erase i) : P = Q :=
  CurrentScore.one_bit F i P Q anti p q same

theorem directionRates (a b A B : ℚ) (ab : b ≤ a) (na : 0 ≤ A) (nb : 0 ≤ B) :
    A+b*B ≤ A+a*B ∧ b*(A+a*B) ≤ a*(A+b*B) :=
  CurrentScore.compare a b A B ab na nb

theorem pairMass (a b n : ℚ) (ab : a ≤ b) (rem : a+b ≤ n) :
    a*(n-a) ≤ b*(n-b) :=
  CurrentScore.product a b n ab rem

theorem remainderMass (S : Finset I) (c p : I → ℚ) (k : I)
    (np : ∀ j, 0 ≤ p j) (pos : 0 < c k)
    (order : ∀ j ∈ S, c k ≤ c j → p k ≤ p j)
    (ratio : ∀ j ∈ S, c j ≤ c k → c j * p k ≤ c k * p j)
    (others : c k ≤ 2 * ∑ j ∈ S, c j) :
    p k ≤ 2 * ∑ j ∈ S, p j :=
  CurrentScore.other_mass S c p k np pos order ratio others

theorem bothScores (m k rest z o : ℚ) (hm : 0 < m)
    (outside : 7/8 ≤ k+rest) (share : k ≤ 2*rest)
    (selected : 7/16 ≤ m*k)
    (zero : k ≤ 4*z) (one : 7*rest ≤ 24*m*o) :
    1/16 < m*z ∧ 1/16 < m*o :=
  CurrentScore.both m k rest z o hm outside share selected zero one

end

section
open CubeTree.PairLift
variable [DecidableEq I] [DecidableEq J]

theorem erasedCorrect (t : Test I J) (g : (I → Bool) → Bool)
    (eq : ∀ x y, closedPairs y → run x y t = g x) (x : I → Bool) :
    (play x (initial t)).v = g x :=
  PairLift.exact_high t g eq x

theorem liftHistory (t : Test I J) (y : Pairs J) (S : Finset J)
    (x : I → Bool) (ok : closedPairs y) :
    PairLift.Sound t y S x (play x (PairLift.erase y S t)) :=
  PairLift.sound t y S x ok

theorem paidPairs (t : Test I J) (y : Pairs J) (S : Finset J)
    (x : I → Bool) (w : I → ℕ) :
    let L := play x (PairLift.erase y S t)
    (∑ k ∈ L.asked, w k) + L.seen.card ≤ S.card + worst w t :=
  PairLift.bill t y S x w

theorem hitPair (t : Test I J) (R : J → Finset I) (ok : PairLift.forces t R)
    (x : I → Bool) (off : (play x (initial t)).v = false)
    (j : J) (miss : j ∉ (play x (initial t)).seen) :
    ∃ i ∈ (play x (initial t)).asked, i ∈ R j :=
  PairLift.touched t R ok x off j miss

theorem pairedReserve (t : Test I J) (R : J → Finset I) (ok : PairLift.forces t R)
    (A : Finset J) (D : ℕ) (d : 1 ≤ D)
    (occ : ∀ i, (A.filter fun j => i ∈ R j).card ≤ D)
    (x : I → Bool) (off : (play x (initial t)).v = false)
    (w : I → ℕ) (pos : ∀ i, 1 ≤ w i)
    (P : Finset I) (sub : P ⊆ (play x (initial t)).asked) :
    A.card ≤ D * ((worst w t - ∑ i ∈ P, w i) + P.card) :=
  PairLift.reserve t R ok A D d occ x off w pos P sub
end

section
open CubeTree.RowBudget

theorem twoScans (D m₀ m t a c : ℚ) (pos : 1 ≤ D)
    (mm : 0 ≤ m) (aa : 0 ≤ a) (tt : 0 ≤ t)
    (rows : m₀ ≤ m+a+D*t) (vote : 128*D^3*c ≤ 2*D*(m₀+D*t)) :
    4*a+4*c-t ≤ 5*a+m :=
  RowBudget.preliminary pos mm aa tt rows vote

theorem pendingRows (D p a u m l x : ℕ) (active : a ≤ D*x)
    (single : u ≤ (128*D^3 + D*p)*a) (pairs : l ≤ D*x)
    (minimal : m ≤ a+D*(u+D*(4*D^2+1)*l)) :
    m ≤ (D+D*((128*D^3+D*p)*D+D*(4*D^2+1)*D))*x :=
  RowBudget.pending active single pairs minimal

theorem twoWitnesses (s r C K z : ℚ) (y₁ y₂ : RowBudget.Path)
    (scale : 16*C ≤ s) (c : 1 ≤ C)
    (first : works s r K y₁) (second : works s r K y₂)
    (sum : z ≤ C*room r y₁+C*room r y₂) :
    K+z+4 ≤ GuardFee.target s r 0 :=
  RowBudget.combine scale c first second sum

theorem smallChildren (A : Finset I) (B : Finset J) (raw : Finset I)
    (covers : J → Finset I) (p : ℕ)
    (todo : ∀ x ∈ A, x ∈ raw ∨ ∃ j ∈ B, x ∈ covers j)
    (cap : ∀ j ∈ B, (covers j).card ≤ p) :
    A.card ≤ raw.card + B.card*p :=
  RowBudget.count_small A B raw covers p todo cap
end

section
theorem shortPrice (t : CubeTree.Tree I) (ok : t.fresh)
    (f : (I → Bool) → Bool) (right : ∀ z, t.eval z = f z)
    (mono : ShortPrice.increasing f) :
    ∃ v P, ShortPrice.forces f v P ∧ P.card ≤ t.rank :=
  ShortPrice.certificate t ok f right mono

theorem completeThreshold (A : Finset I) (p n : I → ℕ) (t : ℕ) (ht : 0 < t) :
    (∃ S ⊆ A, S.Nonempty ∧ (∀ i ∈ S, t ≤ n i) ∧ t ≤ ∑ i ∈ S, p i) ↔
    t ≤ ∑ i ∈ A.filter (fun j => t ≤ n j), p i :=
  ShortPrice.threshold A p n ht

theorem zeroResponse (P : Bool → Prop) (v : Bool → ℕ)
    (live : ∃ b, P b) (one : ∀ b, ¬P b → v b = 0) :
    ∃ b, P b ∧ max (v false) (v true) ≤ v b :=
  DisjointPlay.reply v live one

theorem disjointFees [Fintype J] [DecidableEq J]
    (cost : I → ℕ) (t : CubeTree.Tree I) (v : J → ℕ)
    (ok : DisjointPlay.contract cost t v) :
    ∃ n, DisjointPlay.ZeroPath cost t n ∧ ∑ j, v j ≤ n :=
  DisjointPlay.total cost t v ok

theorem heavyCalls (A : Finset J) (d : J → ℕ) (L u : ℕ)
    (fit : ∑ i ∈ A, d i ≤ L) :
    (A.filter fun i => u ≤ d i).card * u ≤ L :=
  DisjointPlay.large A d L u fit
end

section
open CubeTree.PairLift
variable [DecidableEq I] [DecidableEq J] {H : Type}

theorem enabledHit (t : Test I J) (R : H → Finset I) (h : Early.covered t R)
    (x : I → Bool) (zero : (play x (initial t)).v = false) (j : H) :
    ∃ i ∈ (play x (initial t)).asked, i ∈ R j :=
  Early.hit t R h x zero j

theorem enabledRows [DecidableEq H] (t : Test I J) (R : H → Finset I)
    (h : Early.covered t R) (A : Finset H) (D : ℕ)
    (freq : ∀ i, (A.filter fun j => i ∈ R j).card ≤ D)
    (x : I → Bool) (off : (play x (initial t)).v = false)
    (w : I → ℕ) (pos : ∀ i, 1 ≤ w i)
    (P : Finset I) (sub : P ⊆ (play x (initial t)).asked) :
    A.card ≤ D * ((worst w t - ∑ i ∈ P, w i) + P.card) :=
  Early.rows t R h A D freq x off w pos P sub
end

theorem earlyPaid (A U b D k q : ℕ) (cost : U ≤ b^2*A)
    (reserve : A ≤ D*(q+k)) : U ≤ b^2*D*(q+k) :=
  Early.paid b D k q cost reserve

theorem midLeaves (J d s : ℕ) (prev : s ≤ 6^((J+1)*2^d-J)) :
    6^J*s^2 ≤ 6^((J+1)*2^(d+1)-J) :=
  Early.leaves J d s prev

section
open CubeTree.PriceScan

theorem atWitness (d K : I → ℕ) (B : ℕ) (row : List I)
    (ok : prefixOK d K B row) (used middle : List I)
    (i : I) (tail : List I) (h : row = used ++ middle ++ i :: tail) :
    (used.map K).sum ≤ B*d i ∧ K i ≤ B*d i :=
  PriceScan.later d K B row ok used middle i tail h

theorem atFailure (d K : I → ℕ) (B : ℕ) (row : List I)
    (ok : prefixOK d K B row) (used : List I)
    (i : I) (tail : List I) (h : row = used ++ i :: tail) :
    ((used ++ [i]).map K).sum ≤ B*d i ∧ K i ≤ B*d i :=
  PriceScan.at_end d K B row ok used i tail h

theorem payEarly [DecidableEq I] (A : Finset J) (U P : Finset I) (K w : I → ℕ)
    (g : J → I) (fee : J → ℕ) (D B r : ℕ)
    (hit : ∀ j ∈ A, g j ∈ U)
    (ok : ∀ j ∈ A, fee j ≤ B*w (g j) ∧ K (g j) ≤ B*w (g j))
    (occ : ∀ i ∈ U, (A.filter fun j => g j = i).card ≤ D)
    (sub : P ⊆ U) (all : ∑ i ∈ U, w i ≤ r) :
    ∑ j ∈ A, fee j ≤ B*D*((r - ∑ i ∈ P, w i) +
        ∑ i ∈ P.filter (fun i => K i ≤ B*w i), w i) :=
  PriceScan.charge A U P K w g fee D B r hit ok occ sub all

theorem priceSlack (s w K : ℚ) (large : 32 ≤ s) (pos : 1 ≤ w)
    (small : K ≤ 32*w) : K ≤ 16*s*w-4*s-10*s*w :=
  PriceScan.saving large pos small

theorem priceTotal (s W T q k Z F M : ℚ) (large : 8*T ≤ s) (pos : 1 ≤ T)
    (room : 1 ≤ q) (probes : 1 ≤ k) (shared : 1 ≤ Z)
    (game : F ≤ 16*s*W-4*s*k-10*s*Z) (before : M ≤ T*(q+k+Z)) :
    F+M+4 ≤ GuardFee.target s (W+q) 0 :=
  PriceScan.enough large pos room probes shared game before
end

section
open CubeTree.MarkRounding

theorem roundObjective [DecidableEq I] (F : (I → ℚ) → ℚ)
    (a : ∀ i, affineAt F i) (P : Finset I) (x : I → ℚ)
    (ok : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : I → ℚ, F x ≤ F y ∧ (∀ i ∈ P, y i = 0 ∨ y i = 1) ∧
      ∀ i ∉ P, y i = x i :=
  roundAll F a P x ok

theorem cheapEndpoint [DecidableEq I] (F : (I → ℚ) → ℚ) (i : I)
    (a : affineAt F i) (x : I → ℚ) (lo : 0 ≤ x i) (hi : x i ≤ 1) :
    F x ≤ F (Function.update x i 0) ∨ F x ≤ F (Function.update x i 1) :=
  endpoint F i a x lo hi
end

section
open CubeTree.RowSelection
variable [DecidableEq I] [DecidableEq J]

theorem keptSupport (R : J → Finset I) (A M : Finset J) (z : J → I)
    (hz : ∀ v ∈ A, z v ∈ R v) (v : J) (hv : v ∈ A) :
    R v ⊆ (kept R A M z).biUnion R ↔ v ∈ kept R A M z :=
  surviving R A M z hz v hv

theorem lostWitness (R : J → Finset I) (A M : Finset J) (z : J → I)
    (b : J → J → I) (w : ∀ v ∈ A, ∀ p ∈ M, p ≠ v → b v p ∈ R v ∧ b v p ∉ R p)
    (p : J) (hp : p ∈ M) (bad : p ∉ kept R A M z) :
    ∃ v ∈ A, p ≠ v ∧ z v ∈ R p ∧ ∃ q ∈ M, q ≠ v ∧ q ≠ p ∧ b v p ∈ R q :=
  collision R A M z b w p hp bad
end

section
open CubeTree.ScanPrices

theorem firstCharge (R : J → Finset I) (W u : J → ℚ) (B T : ℚ)
    (alive : ℕ → J → Prop) (P : Finset J) (time : J → ℕ)
    (v : J) (pos : 0 ≤ B) (small : ∀ j ∈ P, u j < T)
    (heavy : ∀ j ∈ P, B*u j < W j)
    (still : ∀ j ∈ P, ∀ t, t ≤ time j → alive t j)
    (covered : ∀ t, (∀ i ∈ R v, ∃ m, alive t m ∧ i ∈ R m) → alive t v)
    (least : ∀ j ∈ P, qualifies R W B T (alive (time j)) v → u j ≤ W v)
    (nonempty : (R v).Nonempty) :
    ∃ i ∈ R v, ∀ j ∈ P, i ∈ R j → u j ≤ W v :=
  earliest R W u B T alive P time v pos small heavy still covered least nonempty

theorem residualMinimum (R : J → Finset I) (W : J → ℚ) (B T : ℚ)
    (alive : J → Prop) (v : J) (pos : 0 < B)
    (covered : (∀ i ∈ R v, ∃ m, alive m ∧ i ∈ R m) → alive v)
    (none : ¬qualifies R W B T alive v) (nonempty : (R v).Nonempty) :
    ∃ i ∈ R v, ∀ m, alive m → i ∈ R m → min T (W m/B) ≤ W v :=
  stopped R W B T alive v pos covered none nonempty

theorem termDeletion (D S R : ℚ) (pos : 1 ≤ D)
    (select : (1/(2*D^3))*S ≤ D*R + (1/(2*D^3))^2*(D^3*S)) :
    S ≤ 4*D^4*R :=
  ScanPrices.deletion pos select

theorem priceDual (D S R U : ℚ) (pos : 1 ≤ D)
    (del : S ≤ 4*D^4*R) (paid : U ≤ D*S) : U ≤ 4*D^5*R :=
  ScanPrices.dual pos del paid

theorem failedCost (d D U C R : ℚ) (pos : 1 ≤ d)
    (select : (1/d)*(d^2*U) ≤ D*R + (1/d)^2*(D^2*d^2*C*R)) :
    U ≤ (D + D^2*C)*R/d :=
  ScanPrices.failed pos select

theorem finalAttempt (d D U C R X : ℚ) (pos : 1 ≤ d) (ok : 0 ≤ R)
    (full : U ≤ (D + D^2*C)*R/d) (last : X ≤ R/d^2) :
    U+X ≤ (1+D+D^2*C)*R/d :=
  ScanPrices.scan pos ok full last

theorem survivingRows (C R B T H L : ℚ) (pos : 0 < B) (cap : 0 < T)
    (cheap : 0 ≤ L) (big : 0 ≤ H)
    (budget : L/B + H*T ≤ C*R) : L ≤ B*C*R ∧ H ≤ C*R/T :=
  ScanPrices.residual pos cap cheap big budget
end

section
open CubeTree.GroupGame
variable [DecidableEq I]

theorem fillBlock (G : Finset I) (j : I) (m : j ∈ G) (x : Option I → Bool) :
    (∀ i ∈ G, fill G j x i = true) ↔ x none = true :=
  GroupGame.conjunction G j m x

theorem restoreBlock (G : Finset I) (x : Option I → Bool) (t : CubeTree.Tree I)
    (fresh : t.fresh) (nonempty : G.Nonempty) :
    ∃ j ∈ G, (GroupGame.merge G t).eval x = t.eval (fill G j x) ∧
    ∀ w, bill (GroupGame.price G w) x (GroupGame.merge G t) ≤ bill w (fill G j x) t :=
  GroupGame.contract G x t fresh nonempty
end

section
open CubeTree.StageBudget

theorem scaleSum (s : List ℕ) (Q : ℕ) (space : spaced s)
    (cap : ∀ q ∈ s, q ≤ Q) : s.sum ≤ 2*Q :=
  StageBudget.geometric s Q space cap

theorem scaleCost (s : List ℕ) (Q A : ℕ) (cost : ℕ → ℕ) (space : spaced s)
    (cap : ∀ q ∈ s, q ≤ Q) (paid : ∀ q ∈ s, cost q ≤ A*q) :
    (s.map cost).sum ≤ 2*A*Q :=
  StageBudget.spending s Q A cost space cap paid

theorem cappedPrice (K w c T : ℕ) (scale : 0 < c)
    (prior : w < T → K ≤ c*w) : min T ((K+c-1)/c) ≤ w :=
  StageBudget.certificate K w c T scale prior

theorem cheapPrice (K c T : ℕ) (scale : 0 < c) (cheap : K < c*T) :
    K ≤ c*min T ((K+c-1)/c) :=
  StageBudget.covers K c T scale cheap

theorem expensivePrice (K c T : ℕ) (scale : 0 < c) (dear : c*T ≤ K) :
    min T ((K+c-1)/c) = T :=
  StageBudget.costly K c T scale dear

theorem inflatedFee (K A c w a s : ℚ) (nonneg : 0 ≤ c) (size : 1 ≤ w)
    (price : a ≤ w) (large : 0 ≤ A)
    (bump : (1+2*A)*c ≤ 12*s) (fee : K ≤ c*a) :
    K + 2*A*c*a ≤ 16*s*w-4*s :=
  StageBudget.slack nonneg size price large bump fee

theorem entropySum (m : ℕ) :
    (∑ j ∈ range (m+1), 2^j*(1+(m-j))) + m + 3 = 4*2^m :=
  StageBudget.exponent m
end

section
open CubeTree.Forgotten

theorem frozenLabels (R : J → Finset I) (A : Finset J)
    (Z Y : Finset I) (x : I → Bool)
    (zero : ∀ i ∈ Z, x i = false) (one : ∀ i ∈ Y, x i = true) :
    wins R A Z Y x ↔ ∃ j ∈ A, ∀ i ∈ R j, x i = true :=
  Forgotten.actual R A Z Y x zero one

variable [DecidableEq I]

theorem triggerZero (R : J → Finset I) (A : Finset J) (i : I)
    (Z Y : Finset I) (x : I → Bool)
    (hit : ∀ j ∈ A, i ∈ R j → ∃ k ∈ R j, k ∈ Z) :
    wins R A Z (insert i Y) x ↔ wins R A (insert i Z) Y x :=
  Forgotten.killed R A i Z Y x hit

theorem stillPinned (P : J → Finset I) (confirmed dead : Finset J)
    (j : J) (i : I) (y : j ∈ confirmed) (z : j ∈ dead) (inside : i ∈ P j) :
    i ∈ confirmed.biUnion P :=
  Forgotten.survivesDeath P confirmed dead j i y z inside

theorem physicalBudget (moves : Finset J) (tested : Finset I) (first : J → I)
    (seen : ∀ a ∈ moves, first a ∈ tested) (inj : Set.InjOn first moves) :
    moves.card ≤ tested.card :=
  Forgotten.witnesses moves tested first seen inj

theorem allPaid (A : Finset J) (P : J → Finset I) (U : Finset I) (D M : ℕ)
    (inside : ∀ v ∈ A, P v ⊆ U) (large : ∀ v ∈ A, M ≤ (P v).card)
    (cap : ∀ i ∈ U, (A.filter fun v => i ∈ P v).card ≤ D) :
    A.card*M ≤ U.card*D :=
  Forgotten.many A P U D M inside large cap
end

theorem rawFees (D B Jc U flags errors : ℕ) (pos : 1 ≤ D)
    (paid : B*(32*(D+1)^2) ≤ U*D) (fresh : Jc ≤ U)
    (count : errors ≤ (D+1)*flags + D*B) :
    8*errors + Jc ≤ 2*U + 8*(D+1)*flags :=
  Forgotten.credit D B Jc U flags errors pos paid fresh count

theorem accumulated (m : ℕ) (r pay : ℕ → ℕ)
    (step : ∀ i < m, pay i + r (i+1) ≤ r i) :
    (∑ j ∈ range m, pay j) + r m ≤ r 0 :=
  TriggerFee.telescope m r pay step

theorem lastRequest (R W flags remaining w : ℕ)
    (prefixPaid : W+flags+remaining ≤ R) (last : w+1 ≤ remaining) :
    W+w+1 ≤ R :=
  TriggerFee.lastCost R W flags remaining w prefixPaid last

theorem chargeScans (Z A Q S J U M gap F : ℚ)
    (ordinary : Z ≤ A + F*M - J/2)
    (scans : S ≤ Q/2) (amount : Q = U+J)
    (nonneg : 0 ≤ F) (drops : M ≤ gap) :
    Z+S ≤ A + F*gap + U/2 :=
  TriggerFee.folded ordinary scans amount nonneg drops

theorem spareScale (c K a w s : ℚ) (price : a ≤ w)
    (paid : K ≤ c*a) (coarse : 0 ≤ c) (strong : c+1 ≤ s)
    (pos : 0 ≤ a) : K + a/2 ≤ s*w :=
  TriggerFee.lowFee price paid coarse strong pos

theorem manyMoves (R W q k K F s : ℚ) (f : 0 ≤ F) (large : 2*F+4 ≤ s)
    (balance : R = W+q) (gap : 1 ≤ q) (count : 0 ≤ k)
    (extra : 2 ≤ q ∨ 2 ≤ k)
    (cost : K ≤ 16*s*W-4*s*k) :
    K + F*q + F + 4 ≤ GuardFee.target s R 0 :=
  TriggerFee.joined f large balance gap count extra cost

theorem loneLow (w F s K : ℚ) (f : 0 ≤ F) (large : 2*F+4 ≤ s)
    (pos : 1 ≤ w) (cheap : K ≤ s*w) :
    K + F + F + 4 ≤ GuardFee.target s (w+1) 0 :=
  TriggerFee.loneCheap f large pos cheap

theorem loneRise (R a b F s K : ℚ) (f : 0 ≤ F) (large : 2*F+4 ≤ s)
    (rise : a+1 ≤ b) (child : K ≤ GuardFee.target s R a) :
    K + F + F + 4 ≤ GuardFee.target s R b :=
  TriggerFee.loneTagged f large rise child

theorem addUnit (B D R m W t n : ℚ) (unit : t ≤ W+n)
    (occ : W ≤ D*R) (many : n ≤ m) (cap : D*R+m ≤ B) : t ≤ B :=
  TriggerFee.extraUnit unit occ many cap

section
open CubeTree.RankBudget

theorem orCheck [DecidableEq I] (f : Finset I → Prop) (U S X : Finset I)
    (inc : ∀ a b, a ⊆ b → f a → f b)
    (live : ∀ i ∈ S, f {i}) (test : ¬ f (U \ S)) (hx : X ⊆ U) :
    f X ↔ ∃ i ∈ S, i ∈ X :=
  RankBudget.disjunction f U S X inc live test hx

theorem andCheck [DecidableEq I] (f : Finset I → Prop) (U S X : Finset I)
    (inc : ∀ a b, a ⊆ b → f a → f b)
    (dead : ∀ i ∈ S, ¬ f (U.erase i)) (test : f S) (hx : X ⊆ U) :
    f X ↔ S ⊆ X :=
  RankBudget.conjunction f U S X inc dead test hx

theorem orderMargin {a b x y d : ℚ} (pos : 0 < d)
    (apart : b+d ≤ a) (left : a ≤ x+d/3) (right : y ≤ b+d/3) :
    y < x :=
  RankBudget.gap pos apart left right

theorem batchOffers (F : Finset (Finset I)) (P : Finset I) (j c : ℕ)
    (inside : ∀ S ∈ F, S ⊆ P) (width : ∀ S ∈ F, S.card = j)
    (price : P.card.choose j * 2^j ≤ 2^c) :
    F.card * 2^j ≤ 2^c :=
  RankBudget.offers F P j c inside width price

theorem branchCopies (A : Finset I) (cost : I → ℕ) (k j b : ℕ)
    (arity : A.card = 2^j) (room : j ≤ b)
    (ok : ∀ i ∈ A, cost i ≤ k*2^(b-j)) :
    (∑ i ∈ A, cost i) ≤ k*2^b :=
  RankBudget.copies A cost k j b arity room ok

theorem advanceCost (b : ℕ) :
    slots (b+1) = 8*slots b + (b+1)*2^(b+1) :=
  RankBudget.advance b

theorem allCosts (b : ℕ) :
    9*slots b + (3*b+4)*2^b = 4*8^b :=
  RankBudget.finiteSum b

theorem allCalls (T : ℕ → ℕ) (start : T 0 ≤ 1)
    (step : ∀ b, 0 < b → T b ≤ 1 +
      ∑ i ∈ range b, (i+1)*2^(i+1)*T (b-(i+1))) (b : ℕ) :
    T b ≤ 8^b :=
  RankBudget.calls T start step b

end

section
open CubeTree.WeightedIncidence

theorem validExtra (D : Finset I) (len : I → ℕ) (t : ℕ) (w : Weight)
    (ok : Valid w) : Valid (extend D len t 5 w) :=
  WeightedIncidence.validExtend D len t w ok

theorem includesFree (D : Finset I) (len : I → ℕ) (t : ℕ) (w : Weight) :
    extend D len t 5 (both w) = both (extend D len t 5 w) :=
  WeightedIncidence.bothExtend D len t w

theorem nextSlot (D : Finset I) (len : I → ℕ) (t : ℕ) (w : Weight)
    (ok : Valid w) (live : D.Nonempty) (n : ℕ) :
    7 * up (extend D len t 5 w) n ≤ 6 * extend D len t 6 (up w) n :=
  WeightedIncidence.oneSlot D len t w ok live n

theorem nextLayer (Z A Z' A' : Weight → ℚ)
    (D : Finset I) (len : I → ℕ) (B : Finset J) (size : J → ℕ)
    (live : D.Nonempty) (j : ℕ)
    (positive : ∀ u v, (∀ n, 7*u n ≤ 6*v n) → 7*Z u ≤ 6*Z v)
    (full : ∀ u, Z' u = ∑ a ∈ B, Z (extend D len (size a) 6 u))
    (part : ∀ u, Valid u → A' (both u) ≤
      ∑ a ∈ B, A (extend D len (size a) 5 (both u)))
    (prev : ∀ v, Valid v → 7^j*A (both v) ≤ 6^j*Z (up v))
    (w : Weight) (ok : Valid w) :
    7^(j+1)*A' (both w) ≤ 6^(j+1)*Z' (up w) :=
  WeightedIncidence.layer Z A Z' A' D len B size live j positive full part prev w ok

theorem weightedTable (B : Finset I) (size : I → ℕ) (u v : Weight)
    (le : ∀ n, 7*u n ≤ 6*v n) :
    7*(∑ i ∈ B, u (size i)) ≤ 6*(∑ i ∈ B, v (size i)) :=
  WeightedIncidence.average B size u v le

theorem paddingWords {K L : Type} (X : Finset I) (Y : Finset J) (P : Finset K) (T : Finset L)
    (a : I → ℚ) (b : J → ℚ) (f : I × K → J × L)
    (nonneg : ∀ j ∈ Y, 0 ≤ b j)
    (inside : ∀ p ∈ X ×ˢ P, f p ∈ Y ×ˢ T)
    (inj : Set.InjOn f (↑(X ×ˢ P) : Set (I × K)))
    (dominates : ∀ p ∈ X ×ˢ P, a p.1 ≤ b (f p).1) :
    (P.card : ℚ) * (∑ i ∈ X, a i) ≤ (T.card : ℚ) * (∑ j ∈ Y, b j) :=
  WeightedIncidence.padding X Y P T a b f nonneg inside inj dominates

end

section
open CubeTree.Frequency

theorem degreeMix (D : Finset I) (hits total weight : I → ℚ) (p : ℚ)
    (w : ∀ i ∈ D, 0 ≤ weight i)
    (localBound : ∀ i ∈ D, hits i ≤ p*total i) :
    (∑ i ∈ D, weight i * hits i) ≤ p*(∑ i ∈ D, weight i * total i) :=
  Frequency.mixture D hits total weight p w localBound

theorem nextDegree (j : ℕ) (hits : ℚ) (a b : ℚ)
    (A : hits ≤ (5/6)^j * a) (B : a ≤ 5/6*b) :
    hits ≤ (5/6)^(j+1)*b :=
  Frequency.compose j hits a b A B

theorem separationFactor (j : ℕ) (large : 20 ≤ j) :
    2*(257/256:ℚ)*(5/6)^j < (7/8)^j ∧
      (257/256:ℚ)*(6/7)^j < (7/8)^j :=
  Frequency.spread j large

theorem earlyRanks {a b x y t r : ℚ}
    (inside : a ≤ t*b) (loss : x ≤ a/256) (enough : b ≤ y)
    (pos : 0 < b) (gamma : 0 ≤ r) (strict : 257/256*t < r) :
    a+x < r*y :=
  Frequency.compareMass inside loss enough pos gamma strict

theorem unseenTail (v p : ℚ)
    (variance : 7/8 ≤ v) (moment : (v-1/4)^2 ≤ 3*v^2*p) :
    25/147 ≤ p :=
  Frequency.fairTail v p variance moment

theorem forcedDepth (p e bad deep correctable : ℚ)
    (tails : 25/147 ≤ p) (cost : p/4 ≤ e)
    (disagree : e ≤ correctable+bad+deep)
    (rare : bad ≤ 1/256) (accurate : correctable ≤ 1/64) :
    1/64 ≤ deep :=
  Frequency.depthMass p e bad deep correctable tails cost disagree rare accurate

theorem leafFrontier (q leaves : ℕ) (d : 6 ≤ q)
    (mass : 2^q ≤ 64*leaves) :
    2^(q-6) ≤ leaves :=
  Frequency.frontier q leaves d mass

end

section
open CubeTree.ScanCalibration

theorem orderNested (D : Finset I) (X : I → ℕ) (mid : ℕ)
    {a b : ℕ} (h : a ≤ b) :
    responses D X mid a ⊆ responses D X mid b :=
  ScanCalibration.nested D X mid h

theorem orderDistinguished (D : Finset I) (X : I → ℕ) (mid : ℕ)
    {a b : ℕ} (h : a < b) (meet : ∃ i ∈ D, X i + a = mid) :
    (responses D X mid a).card < (responses D X mid b).card :=
  ScanCalibration.separates D X mid h meet

theorem orderComplete (D : Finset I) (X : I → ℕ) (mid w a b : ℕ)
    (cover : ∀ v < w, ∃ i ∈ D, X i + v = mid)
    (maxb : b ≤ w) :
    (responses D X mid a).card < (responses D X mid b).card ↔ a < b :=
  ScanCalibration.recover D X mid w a b cover maxb

theorem orderValid (D : Finset I) (X : I → ℕ) (mid a b : ℕ)
    (distinct : (responses D X mid a).card ≠ (responses D X mid b).card) :
    (responses D X mid a).card < (responses D X mid b).card ↔ a < b :=
  ScanCalibration.strictOrder D X mid a b distinct

theorem calibratePoint (a b w p v : ℕ) (matchSum : a+b = p*w) (short : v ≤ w) :
    a+b+0+(w-v)+v = (p+1)*w :=
  ScanCalibration.midpoint a b w p v matchSum short

theorem marksPaid (A : Finset I) (length : I → ℕ) (cost : ℕ)
    (positive : ∀ i ∈ A, 0 < length i)
    (overflow : cost < A.card + ∑ i ∈ A, (length i-1)) :
    cost < ∑ i ∈ A, length i :=
  ScanCalibration.remaining A length cost positive overflow

theorem mixedFrequencies {a b i j g : ℚ} (pos : 0 < g)
    (useful : 0 < max a b) (ht : i ≤ (g/3)*a) (bt : j ≤ (g/3)*b) :
    i+j < g * max a b :=
  ScanCalibration.twoSets pos useful ht bt

theorem predictorDepth {err stopped p q z e : ℚ}
    (weak : 1/2-2*p-z ≤ stopped)
    (agree : stopped ≤ err+q+4*p+z)
    (accurate : err ≤ e) :
    1/2-e-6*p-2*z ≤ q :=
  ScanCalibration.chargeTail weak agree accurate

theorem outputCount (q leaves nodes : ℕ) (mass : 2^q ≤ 64*nodes)
    (inside : nodes ≤ leaves) (large : 6 ≤ q) :
    2^(q-6) ≤ leaves :=
  ScanCalibration.forceLeaves q leaves nodes mass inside large

end

section
open CubeTree.Proposal

theorem pathWeights (S : Finset I) (p measured truth : I → ℚ) (e : ℚ)
    (positive : ∀ i ∈ S, 0 ≤ p i) (total : ∑ i ∈ S, p i = 1)
    (accurate : ∀ i ∈ S, truth i ≤ measured i + e) :
    (∑ i ∈ S, p i * truth i) ≤ (∑ i ∈ S, p i * measured i) + e :=
  Proposal.uniform S p measured truth e positive total accurate

theorem trialError (p good m best e : ℚ)
    (compare : m ≤ best) (selected : p ≤ m+e/2)
    (available : best ≤ good+e/2) : p ≤ good+e :=
  Proposal.chooseTree p good m best e compare selected available

theorem allReplies (j : ℕ) (pos : 1 ≤ j) :
    18*2^j ≤ 6^(j+1) :=
  Proposal.failures j pos

theorem squarePrice (j : ℕ) : (j+1)^2 ≤ 4^j :=
  Proposal.square j

theorem priceTerm (i : ℕ) :
    6*(i+1)^2*2^(i+1) ≤ 12*8^i :=
  Proposal.factor i

theorem finiteTrials (b : ℕ) : 2*slots b + 8^b = 32^b :=
  Proposal.slotsFormula b

theorem sampledCalls (T : ℕ → ℕ) (base : T 0 ≤ 1)
    (grow : ∀ b, 0 < b → T b ≤ 1 +
      ∑ i ∈ range b, 6*(i+1)^2*2^(i+1)*T (b-(i+1))) (b : ℕ) :
    T b ≤ 32^b :=
  Proposal.work T base grow b

end

end Acceptance

#print axioms CubeTree.Grid.missing
#print axioms CubeTree.Product.composition
#print axioms CubeTree.learner
#print axioms CubeTree.Interleave.product

#print axioms CubeTree.Tree.excess
#print axioms CubeTree.RankSearch.terminal

#print axioms CubeTree.Tree.necessary_total
#print axioms CubeTree.Reset.comparator
#print axioms CubeTree.Moments.adaptive
#print axioms CubeTree.Iteration.double
#print axioms CubeTree.Ten.spectrum
#print axioms CubeTree.Shadow.two_orientations
#print axioms CubeTree.Faces.width
#print axioms CubeTree.Placement.catalogue
#print axioms CubeTree.Reset.optimum
#print axioms CubeTree.Hidden.fresh_bit
#print axioms CubeTree.Packing.either
#print axioms CubeTree.Tree.witnessed_cover
#print axioms CubeTree.Cone.product
#print axioms CubeTree.Bill.bill
#print axioms CubeTree.Leader.minimal
#print axioms CubeTree.Tree.zero_leaf
#print axioms CubeTree.Selector.missed
#print axioms CubeTree.Selector.large_fibers
#print axioms CubeTree.Reserve.path_budget
#print axioms CubeTree.Reserve.joined
#print axioms CubeTree.Reserve.coarse_bill
#print axioms CubeTree.Six.five
#print axioms CubeTree.Six.faces
#print axioms CubeTree.Committed.retain_touched
#print axioms CubeTree.Committed.all_meet
#print axioms CubeTree.Reset.true_root
#print axioms CubeTree.Simulation.transfer
#print axioms CubeTree.Slot.separator
#print axioms CubeTree.Ranked.rank_bound
#print axioms CubeTree.Slot.shortlist
#print axioms CubeTree.Slot.mentioned
#print axioms CubeTree.Defer.prefix_bound
#print axioms CubeTree.Defer.one_left
#print axioms CubeTree.Phases.spare
#print axioms CubeTree.Phases.large
#print axioms CubeTree.Survey.cancellation
#print axioms CubeTree.Survey.last_probe
#print axioms CubeTree.Survey.both
#print axioms CubeTree.Survey.either
#print axioms CubeTree.Survey.inside
#print axioms CubeTree.Survey.keep_weight
#print axioms CubeTree.Survey.finishes
#print axioms CubeTree.Powered.spare
#print axioms CubeTree.Powered.large
#print axioms CubeTree.Powered.close
#print axioms CubeTree.Hits.simulation
#print axioms CubeTree.Hits.shrink
#print axioms CubeTree.Hits.reduce
#print axioms CubeTree.Hits.done
#print axioms CubeTree.Hits.target
#print axioms CubeTree.Hits.one_request
#print axioms CubeTree.Deductions.double_count
#print axioms CubeTree.Deductions.hit_price
#print axioms CubeTree.Deductions.deduct
#print axioms CubeTree.Discount.predict
#print axioms CubeTree.Discount.plug_fee
#print axioms CubeTree.Discount.rank_truncated
#print axioms CubeTree.Discount.paid_tail
#print axioms CubeTree.Discount.omitted
#print axioms CubeTree.Discount.clean
#print axioms CubeTree.Discount.cap_twice
#print axioms CubeTree.Discount.reach
#print axioms CubeTree.Discount.guarantee
#print axioms CubeTree.LastRead.stable
#print axioms CubeTree.LastRead.last
#print axioms CubeTree.LastRead.conjunction
#print axioms CubeTree.Margin.alternate
#print axioms CubeTree.Margin.candidate
#print axioms CubeTree.Margin.overshoot
#print axioms CubeTree.Margin.abandon
#print axioms CubeTree.Margin.replay
#print axioms CubeTree.Margin.scale
#print axioms CubeTree.Margin.slot_price
#print axioms CubeTree.Direction.both
#print axioms CubeTree.Direction.live
#print axioms CubeTree.Direction.minimum
#print axioms CubeTree.Direction.lower
#print axioms CubeTree.Direction.positive
#print axioms CubeTree.Direction.unit
#print axioms CubeTree.Direction.fix_le
#print axioms CubeTree.Direction.split
#print axioms CubeTree.Direction.budget
#print axioms CubeTree.Port.enlarge
#print axioms CubeTree.Port.at_end
#print axioms CubeTree.Port.descend
#print axioms CubeTree.Port.simulate
#print axioms CubeTree.Port.down
#print axioms CubeTree.Port.ordered
#print axioms CubeTree.Port.fixed_label
#print axioms CubeTree.Port.one_name
#print axioms CubeTree.Port.refine_one
#print axioms CubeTree.Port.refine_both
#print axioms CubeTree.Port.continuations
#print axioms CubeTree.Port.attach_leaves
#print axioms CubeTree.Port.attach_eval
#print axioms CubeTree.Port.allow
#print axioms CubeTree.Port.silent
#print axioms CubeTree.Port.constant_exit
#print axioms CubeTree.Port.divide
#print axioms CubeTree.Port.exit_count
#print axioms CubeTree.Port.traverse
#print axioms CubeTree.Port.final_stage
#print axioms CubeTree.Port.two_trees
#print axioms CubeTree.Port.ordered_tree
#print axioms CubeTree.WitnessPlay.new_bit
#print axioms CubeTree.WitnessPlay.progress
#print axioms CubeTree.WitnessPlay.projection
#print axioms CubeTree.WitnessPlay.discoveries
#print axioms CubeTree.BoardCuts.shared
#print axioms CubeTree.BoardCuts.remove
#print axioms CubeTree.BoardCuts.packing
#print axioms CubeTree.BoardCuts.few
#print axioms CubeTree.BoardCuts.indistinct
#print axioms CubeTree.BoardCuts.admissible
#print axioms CubeTree.BoardGate.increasing
#print axioms CubeTree.BoardGate.section_at
#print axioms CubeTree.BoardGate.unmatched
#print axioms CubeTree.BoardGate.activation
#print axioms CubeTree.BoardGate.all_high
#print axioms CubeTree.Traffic.recover
#print axioms CubeTree.Traffic.volume
#print axioms CubeTree.Traffic.total_work
#print axioms CubeTree.Boundary.submodular
#print axioms CubeTree.Boundary.dominate
#print axioms CubeTree.Boundary.extra
#print axioms CubeTree.Boundary.spent
#print axioms CubeTree.Thinning.capture
#print axioms CubeTree.Thinning.length
#print axioms CubeTree.Thinning.late
#print axioms CubeTree.Thinning.paid
#print axioms CubeTree.Serial.product
#print axioms CubeTree.Serial.correct
#print axioms CubeTree.Serial.zeros
#print axioms CubeTree.Serial.ones
#print axioms CubeTree.Serial.charge
#print axioms CubeTree.Serial.optimal
#print axioms CubeTree.DownCut.cut
#print axioms CubeTree.Race.increase
#print axioms CubeTree.Race.affine
#print axioms CubeTree.Race.adaptive
#print axioms CubeTree.Lookahead.quadraticConvex
#print axioms CubeTree.Lookahead.Experiment.reserve
#print axioms CubeTree.Lookahead.weakTest
#print axioms CubeTree.Lookahead.frequency
#print axioms CubeTree.Lookahead.reroot
#print axioms CubeTree.Forecast.peak
#print axioms CubeTree.Forecast.horizon
#print axioms CubeTree.Telescope.Plan.stopped
#print axioms CubeTree.Telescope.transfer
#print axioms CubeTree.WeightedCherry.separator
#print axioms CubeTree.WeightedCherry.destinations
#print axioms CubeTree.WeightedCherry.separated
#print axioms CubeTree.Augment.obstruction
#print axioms CubeTree.Augment.grow
#print axioms CubeTree.Augment.all_survive
#print axioms CubeTree.Augment.many_bases
#print axioms CubeTree.MatroidFee.radius
#print axioms CubeTree.MatroidFee.unexpected
#print axioms CubeTree.MatroidFee.compose
#print axioms CubeTree.MatroidFee.one_child
#print axioms CubeTree.MatroidFee.shrink
#print axioms CubeTree.MatroidFee.extra_slots
#print axioms CubeTree.MatroidFee.overhead
#print axioms CubeTree.MatroidFee.local_bound
#print axioms CubeTree.MatroidFee.dominant
#print axioms CubeTree.Orient.hit
#print axioms CubeTree.Orient.lowRim
#print axioms CubeTree.Orient.highRim
#print axioms CubeTree.Orient.missing
#print axioms CubeTree.Orient.extra
#print axioms CubeTree.Orient.order
#print axioms CubeTree.Orient.partner
#print axioms CubeTree.Orient.sameType
#print axioms CubeTree.Orient.puncturedExchange
#print axioms CubeTree.Orient.rimExchange
#print axioms CubeTree.Orient.histories
#print axioms CubeTree.Orient.early
#print axioms CubeTree.Orient.room
#print axioms CubeTree.GridSwitch.increasing
#print axioms CubeTree.GridSwitch.price
#print axioms CubeTree.Width.risk
#print axioms CubeTree.Width.second
#print axioms CubeTree.Width.repeated
#print axioms CubeTree.Width.cut
#print axioms CubeTree.Width.contradiction
#print axioms CubeTree.Rule.controller
#print axioms CubeTree.Rule.force
#print axioms CubeTree.Rule.events
#print axioms CubeTree.SearchCount.histories
#print axioms CubeTree.SearchCount.copies
#print axioms CubeTree.Pivot.tally
#print axioms CubeTree.Pivot.completions
#print axioms CubeTree.Pivot.clearBand
#print axioms CubeTree.Colour.fromResidues
#print axioms CubeTree.Colour.many
#print axioms CubeTree.Pivot.interference
#print axioms CubeTree.Pivot.totalChildren
#print axioms CubeTree.Pivot.middleMass
#print axioms CubeTree.Pivot.margin
#print axioms CubeTree.Amplify.combine
#print axioms CubeTree.Amplify.amplify
#print axioms CubeTree.Amplify.contract
#print axioms CubeTree.Amplify.error

#print axioms CubeTree.Marker.permits
#print axioms CubeTree.Marker.local_key
#print axioms CubeTree.Marker.opposing
#print axioms CubeTree.Marker.keep
#print axioms CubeTree.Marker.reverse
#print axioms CubeTree.Marker.nearby
#print axioms CubeTree.Marker.apart
#print axioms CubeTree.Marker.hit
#print axioms CubeTree.Marker.voting
#print axioms CubeTree.Marker.deficit
#print axioms CubeTree.Marker.dense_prefix
#print axioms CubeTree.GridTerms.tally
#print axioms CubeTree.GridTerms.one_winner
#print axioms CubeTree.GridTerms.strict_score
#print axioms CubeTree.GridTerms.early
#print axioms CubeTree.Overlap.once
#print axioms CubeTree.Overlap.inverse
#print axioms CubeTree.Overlap.error

#print axioms CubeTree.Transcript.triangle
#print axioms CubeTree.Transcript.extend
#print axioms CubeTree.Transcript.edge_weight
#print axioms CubeTree.Transcript.exceptional
#print axioms CubeTree.Transcript.heavy_vote
#print axioms CubeTree.Locale.far_base
#print axioms CubeTree.Locale.exclude
#print axioms CubeTree.Locale.new_mass
#print axioms CubeTree.Deletion.product_bound
#print axioms CubeTree.Deletion.avoid
#print axioms CubeTree.Tribes.retain
#print axioms CubeTree.Tribes.reciprocal
#print axioms CubeTree.Tribes.slack
#print axioms CubeTree.Tribes.fresh
#print axioms CubeTree.Tribes.fresh_zero
#print axioms CubeTree.Scaling.gain
#print axioms CubeTree.Scaling.allocation
#print axioms CubeTree.Scaling.endpoint
#print axioms CubeTree.Scaling.union_bound

#print axioms CubeTree.GuardWeight.another
#print axioms CubeTree.GuardWeight.incidence
#print axioms CubeTree.GuardWeight.sharing
#print axioms CubeTree.GuardWeight.charges
#print axioms CubeTree.GuardWeight.weighted
#print axioms CubeTree.GuardFee.covers
#print axioms CubeTree.GuardFee.votes
#print axioms CubeTree.GuardFee.scale
#print axioms CubeTree.GuardFee.low
#print axioms CubeTree.GuardFee.many
#print axioms CubeTree.GuardFee.tag
#print axioms CubeTree.GuardFee.replay
#print axioms CubeTree.GuardFee.copies
#print axioms CubeTree.GroupOrder.replace
#print axioms CubeTree.GroupOrder.weight
#print axioms CubeTree.GroupOrder.omission
#print axioms CubeTree.GroupOrder.second
#print axioms CubeTree.GroupOrder.exceptional
#print axioms CubeTree.GroupOrder.tail
#print axioms CubeTree.GroupOrder.leaves
#print axioms CubeTree.PrivateMarks.flip_sign
#print axioms CubeTree.PrivateMarks.missing
#print axioms CubeTree.PrivateMarks.path
#print axioms CubeTree.PrivateMarks.expand
#print axioms CubeTree.PrivateMarks.simultaneous
#print axioms CubeTree.MarkSearch.necessary
#print axioms CubeTree.MarkSearch.sufficient
#print axioms CubeTree.MarkSearch.existence
#print axioms CubeTree.MarkSearch.transfer
#print axioms CubeTree.GatePath.mandatory
#print axioms CubeTree.GatePath.all_ones
#print axioms CubeTree.GatePath.outside
#print axioms CubeTree.GatePath.all_queries
#print axioms CubeTree.GatePath.rounds
#print axioms CubeTree.GatePath.passages

#print axioms CubeTree.CurrentScore.one_bit
#print axioms CubeTree.CurrentScore.compare
#print axioms CubeTree.CurrentScore.product
#print axioms CubeTree.CurrentScore.other_mass
#print axioms CubeTree.CurrentScore.both

#print axioms CubeTree.PairLift.stays
#print axioms CubeTree.PairLift.sound
#print axioms CubeTree.PairLift.high_bill
#print axioms CubeTree.PairLift.bill
#print axioms CubeTree.PairLift.exact_high
#print axioms CubeTree.PairLift.touched
#print axioms CubeTree.PairLift.selected
#print axioms CubeTree.PairLift.account
#print axioms CubeTree.PairLift.reserve
#print axioms CubeTree.RowBudget.preliminary
#print axioms CubeTree.RowBudget.pending
#print axioms CubeTree.RowBudget.combine
#print axioms CubeTree.RowBudget.count_small
#print axioms CubeTree.ShortPrice.pins
#print axioms CubeTree.ShortPrice.certificate
#print axioms CubeTree.ShortPrice.threshold
#print axioms CubeTree.DisjointPlay.reply
#print axioms CubeTree.DisjointPlay.change
#print axioms CubeTree.DisjointPlay.total
#print axioms CubeTree.DisjointPlay.large
#print axioms CubeTree.Early.hit
#print axioms CubeTree.Early.rows
#print axioms CubeTree.Early.paid
#print axioms CubeTree.Early.leaves

#print axioms CubeTree.PriceScan.later
#print axioms CubeTree.PriceScan.at_end
#print axioms CubeTree.PriceScan.loadBound
#print axioms CubeTree.PriceScan.splitBill
#print axioms CubeTree.PriceScan.charge
#print axioms CubeTree.PriceScan.saving
#print axioms CubeTree.PriceScan.enough

#print axioms CubeTree.MarkRounding.linear
#print axioms CubeTree.MarkRounding.cross
#print axioms CubeTree.MarkRounding.addFamily
#print axioms CubeTree.MarkRounding.endpoint
#print axioms CubeTree.MarkRounding.roundAll
#print axioms CubeTree.MarkRounding.separate
#print axioms CubeTree.MarkRounding.price
#print axioms CubeTree.RowSelection.subset
#print axioms CubeTree.RowSelection.outside
#print axioms CubeTree.RowSelection.surviving
#print axioms CubeTree.RowSelection.collision
#print axioms CubeTree.RowSelection.afterCancellation
#print axioms CubeTree.RowSelection.selection
#print axioms CubeTree.ScanPrices.earliest
#print axioms CubeTree.ScanPrices.stopped
#print axioms CubeTree.ScanPrices.deletion
#print axioms CubeTree.ScanPrices.dual
#print axioms CubeTree.ScanPrices.failed
#print axioms CubeTree.ScanPrices.scan
#print axioms CubeTree.ScanPrices.residual
#print axioms CubeTree.GroupGame.conjunction
#print axioms CubeTree.GroupGame.passed
#print axioms CubeTree.GroupGame.lift
#print axioms CubeTree.GroupGame.contract
#print axioms CubeTree.StageBudget.geometric
#print axioms CubeTree.StageBudget.spending
#print axioms CubeTree.StageBudget.inflated
#print axioms CubeTree.StageBudget.certificate
#print axioms CubeTree.StageBudget.covers
#print axioms CubeTree.StageBudget.costly
#print axioms CubeTree.StageBudget.slack
#print axioms CubeTree.StageBudget.exponent

#print axioms CubeTree.Forgotten.actual
#print axioms CubeTree.Forgotten.killed
#print axioms CubeTree.Forgotten.survivesDeath
#print axioms CubeTree.Forgotten.witnesses
#print axioms CubeTree.Forgotten.many
#print axioms CubeTree.Forgotten.credit
#print axioms CubeTree.TriggerFee.telescope
#print axioms CubeTree.TriggerFee.lastCost
#print axioms CubeTree.TriggerFee.folded
#print axioms CubeTree.TriggerFee.lowFee
#print axioms CubeTree.TriggerFee.joined
#print axioms CubeTree.TriggerFee.loneCheap
#print axioms CubeTree.TriggerFee.loneTagged
#print axioms CubeTree.TriggerFee.extraUnit

#print axioms CubeTree.RankBudget.disjunction
#print axioms CubeTree.RankBudget.conjunction
#print axioms CubeTree.RankBudget.gap
#print axioms CubeTree.RankBudget.offers
#print axioms CubeTree.RankBudget.copies
#print axioms CubeTree.RankBudget.advance
#print axioms CubeTree.RankBudget.finiteSum
#print axioms CubeTree.RankBudget.calls
#print axioms CubeTree.WeightedIncidence.validExtend
#print axioms CubeTree.WeightedIncidence.bothExtend
#print axioms CubeTree.WeightedIncidence.oneSlot
#print axioms CubeTree.WeightedIncidence.layer
#print axioms CubeTree.WeightedIncidence.average
#print axioms CubeTree.WeightedIncidence.padding
#print axioms CubeTree.Frequency.mixture
#print axioms CubeTree.Frequency.compose
#print axioms CubeTree.Frequency.spread
#print axioms CubeTree.Frequency.compareMass
#print axioms CubeTree.Frequency.fairTail
#print axioms CubeTree.Frequency.depthMass
#print axioms CubeTree.Frequency.frontier

#print axioms CubeTree.ScanCalibration.nested
#print axioms CubeTree.ScanCalibration.separates
#print axioms CubeTree.ScanCalibration.recover
#print axioms CubeTree.ScanCalibration.strictOrder
#print axioms CubeTree.ScanCalibration.midpoint
#print axioms CubeTree.ScanCalibration.remaining
#print axioms CubeTree.ScanCalibration.twoSets
#print axioms CubeTree.ScanCalibration.chargeTail
#print axioms CubeTree.ScanCalibration.forceLeaves
#print axioms CubeTree.Proposal.uniform
#print axioms CubeTree.Proposal.chooseTree
#print axioms CubeTree.Proposal.failures
#print axioms CubeTree.Proposal.square
#print axioms CubeTree.Proposal.factor
#print axioms CubeTree.Proposal.slotsFormula
#print axioms CubeTree.Proposal.work
