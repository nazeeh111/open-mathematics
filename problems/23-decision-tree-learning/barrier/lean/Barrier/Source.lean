import Barrier.Proof

open Finset
open scoped BigOperators

namespace UniformBarrier

/-- Endpoints are distinct vertices. The edge type is an index set, so
several copies of a constraint count separately. -/
structure Game (V E Y : Type) where
  u : E → V
  v : E → V
  diff : ∀ e, u e ≠ v e
  accepts : E → Y → Y → Bool

namespace Game

variable {V E Y : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype Y] [DecidableEq Y] (G : Game V E Y)

def Solved : Prop := ∃ a : V → Y, ∀ e, G.accepts e (a (G.u e)) (a (G.v e)) = true

def Low (T : ℕ) : Prop :=
  ∀ a : V → Y, (univ.filter fun e => G.accepts e (a (G.u e)) (a (G.v e))).card *
      T^2 * 16 ≤ Fintype.card E

/-- Put two requested symbols in a word, remembering the old symbols. -/
def patch {Z : Type} (u v : V) (i j : Z) (x : V → Z) : V → Z :=
  fun w => if w = u then i else if w = v then j else x w

omit [Fintype V] in
theorem patch_injective {Z : Type} (u v : V) (i j : Z) :
    Function.Injective (fun x : V → Z => (patch u v i j x, x u, x v)) := by
  intro x y h
  have hx := congrArg Prod.fst h
  have hs : (x u, x v) = (y u, y v) := congrArg Prod.snd h
  funext w
  by_cases hu : w = u
  · exact hu.symm ▸ (congrArg Prod.fst hs : x u = y u)
  by_cases hv : w = v
  · exact hv.symm ▸ (congrArg Prod.snd hs : x v = y v)
  simpa [patch, hu, hv] using congrFun hx w

omit [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y] in
theorem fixing_two {T : ℕ} (label : V → Fin T → Y) (e : E)
    (i j : Fin T) (h : G.accepts e (label (G.u e) i) (label (G.v e) j) = true) :
    Fintype.card (V → Fin T) ≤
      (univ.filter fun x : V → Fin T =>
        G.accepts e (label (G.u e) (x (G.u e))) (label (G.v e) (x (G.v e)))).card * T^2 := by
  let good := univ.filter fun x : V → Fin T =>
    G.accepts e (label (G.u e) (x (G.u e))) (label (G.v e) (x (G.v e)))
  let out := good ×ˢ (univ : Finset (Fin T × Fin T))
  have size : out.card = good.card * T^2 := by simp [out, sq]
  change Fintype.card (V → Fin T) ≤ good.card * T^2
  rw [← size, ← card_univ]
  apply card_le_card_of_injOn (fun x => (patch (G.u e) (G.v e) i j x, x (G.u e), x (G.v e)))
  · intro x _
    simp [out, good, patch, (G.diff e).symm, h]
  exact (patch_injective _ _ _ _).injOn

/- A list of at most T labels at each vertex is represented by a
possibly repeating function. Count all choices, including choices at
isolated vertices. -/
omit [DecidableEq E] [Fintype Y] [DecidableEq Y] in
theorem rounding {T : ℕ} (ht : 0 < T) (low : G.Low T)
    (label : V → Fin T → Y) (S : Finset E)
    (compat : ∀ e ∈ S, ∃ i j, G.accepts e (label (G.u e) i) (label (G.v e) j) = true) :
    S.card * 16 ≤ Fintype.card E := by
  letI : NeZero T := ⟨ht.ne'⟩
  let Ω : Finset (V → Fin T) := univ
  let R := fun (e : E) (x : V → Fin T) =>
    G.accepts e (label (G.u e) (x (G.u e))) (label (G.v e) (x (G.v e))) = true
  letI : DecidableRel R := fun e x => inferInstanceAs (Decidable
    (G.accepts e (label (G.u e) (x (G.u e))) (label (G.v e) (x (G.v e))) = true))
  let d := Fintype.card E / (T^2*16)
  have den : 0 < T^2 * 16 := Nat.mul_pos (Nat.pow_pos ht) (by decide)
  have cap : ∀ x ∈ Ω, (S.filter fun e => R e x).card ≤ d := by
    intro x _
    apply (Nat.le_div_iff_mul_le den).mpr
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_le_card (filter_subset_filter (fun e => R e x) (subset_univ S))))).trans
        (low (fun v => label v (x v)))
  have total := total_degree S Ω R d cap
  have hit : ∀ e ∈ S, Ω.card ≤ (Ω.filter (R e)).card * T^2 := by
    intro e he
    obtain ⟨i,j,hij⟩ := compat e he
    simpa only [Ω, card_univ, R] using G.fixing_two label e i j hij
  have sum := sum_le_sum hit
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.sum_mul] at sum
  have estimate := sum.trans (Nat.mul_le_mul_right _ total)
  have hp : 0 < Ω.card := card_pos.mpr univ_nonempty
  apply Nat.le_of_mul_le_mul_left _ hp
  have divle : d * (T^2 * 16) ≤ Fintype.card E := Nat.div_mul_le_self _ _
  linarith only [Nat.mul_le_mul_right 16 estimate, Nat.mul_le_mul_left Ω.card divle]

variable {C : Type} [Fintype C] [DecidableEq C] (group : V → C)

/-- Rows enumerate all assignments, even for a partially filled group. -/
abbrev Row {V C : Type} (group : V → C) (Y : Type) :=
  Σ c : C, ({v // group v = c} → Y)

variable [Inhabited Y]

def read (r : Row group Y) (v : V) : Y :=
  if hv : group v = r.1 then r.2 ⟨v,hv⟩ else default

abbrev Rect :=
  {z : E × Finset Y × Finset Y //
    ∀ a ∈ z.2.1, ∀ b ∈ z.2.2, G.accepts z.1 a b = false}

def hits (r : Row group Y) (v : V) (P : Finset Y) : Prop :=
  r.1 = group v ∧ read group r v ∉ P

instance hitsDec (r : Row group Y) (v : V) (P : Finset Y) :
    Decidable (hits group r v P) := inferInstanceAs (Decidable
      (r.1 = group v ∧ read group r v ∉ P))

def incidence (j : G.Rect) : Finset (Row group Y) :=
  univ.filter fun r => hits group r (G.u j.val.1) j.val.2.1 ∨
                       hits group r (G.v j.val.1) j.val.2.2

def offered (U : Finset (Row group Y)) (v : V) : Finset Y :=
  (U.filter fun r => r.1 = group v).image (fun r => read group r v)

def agenda (c : C) : Finset E :=
  univ.filter fun e => group (G.u e) = c ∨ group (G.v e) = c

omit [Fintype E] [DecidableEq E] in
theorem cover (sat : G.Solved) :
    ∃ U : Finset (Row group Y), U.card ≤ Fintype.card C ∧
      ∀ j, ∃ r ∈ U, r ∈ G.incidence group j := by
  obtain ⟨a, ha⟩ := sat
  let row : C → Row group Y := fun c => ⟨c, fun v => a v.val⟩
  refine ⟨univ.image row, card_image_le.trans card_univ.le, ?_⟩
  intro j
  let u := G.u j.val.1
  let v := G.v j.val.1
  have which : a u ∉ j.val.2.1 ∨ a v ∉ j.val.2.2 := by
    by_contra! both
    exact Bool.noConfusion ((ha j.val.1).symm.trans (j.property _ both.1 _ both.2))
  rcases which with h | h
  · refine ⟨row (group u), mem_image_of_mem _ (mem_univ _),
      mem_filter.mpr ⟨mem_univ _, Or.inl ⟨rfl, ?_⟩⟩⟩
    simpa [u, row, read] using h
  refine ⟨row (group v), mem_image_of_mem _ (mem_univ _),
    mem_filter.mpr ⟨mem_univ _, Or.inr ⟨rfl, ?_⟩⟩⟩
  simpa [v, row, read] using h

omit [Fintype Y] [DecidableEq Y] in
theorem list_labels {T : ℕ} (S : Finset Y) :
    ∃ f : Fin T → Y, S.card ≤ T → ∀ y ∈ S, ∃ i, f i = y := by
  classical
  by_cases h : S.card ≤ T
  · obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin T) by simpa using h)
    let f : Fin T → Y := fun i => if p : ∃ z, g z = i then p.choose.val else default
    refine ⟨f, fun _ y hy => ⟨g ⟨y,hy⟩, ?_⟩⟩
    have hz : ∃ z, g z = g ⟨y,hy⟩ := ⟨_,rfl⟩
    simp only [f, dif_pos hz, g.injective hz.choose_spec]
  exact ⟨fun _ => default, fun h' => (h h').elim⟩

omit [Fintype C] [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Inhabited Y] in
theorem blocked {K T d : ℕ} (U : Finset (Row group Y)) (hU : U.card ≤ K)
    (ht : 0 < T) (budget : 8*K*d ≤ Fintype.card E * T)
    (cap : ∀ c, (G.agenda group c).card ≤ d)
    (heavy : Finset C) (hc : ∀ c ∈ heavy, T ≤ (U.filter fun r => r.1 = c).card) :
    8 * (heavy.biUnion (G.agenda group)).card ≤ Fintype.card E := by
  have sum := total_degree heavy U (fun c r => r.1 = c) 1
    (fun _ _ => card_le_one.mpr (fun _ hi _ hj =>
      (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have size := sum_le_sum hc
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at size
  have hle : heavy.card * T ≤ K := (size.trans sum).trans (by simpa using hU)
  have hu : (heavy.biUnion (G.agenda group)).card ≤ heavy.card * d :=
    card_biUnion_le.trans (by
      simpa using sum_le_card_nsmul heavy (fun c => (G.agenda group c).card) d (fun c _ => cap c))
  apply Nat.le_of_mul_le_mul_right _ ht
  linarith only [budget, Nat.mul_le_mul_right d hle, Nat.mul_le_mul_right T hu]

def Compatible (U : Finset (Row group Y)) (e : E) : Prop :=
  ∃ a ∈ offered group U (G.u e), ∃ b ∈ offered group U (G.v e), G.accepts e a b = true

omit [DecidableEq E] in
theorem missed (U : Finset (Row group Y)) (S : Finset E)
    (invalid : ∀ e ∈ S, ¬G.Compatible group U e) :
    S.card ≤ (univ.filter fun j => Disjoint (G.incidence group j) U).card := by
  apply card_le_card_of_surjOn (fun j : G.Rect => j.val.1)
  intro e he
  let P := offered group U (G.u e)
  let Q := offered group U (G.v e)
  have hr : ∀ a ∈ P, ∀ b ∈ Q, G.accepts e a b = false := by
    intro a ha b hb
    exact Bool.eq_false_iff.mpr (fun h => invalid e he ⟨a, ha, b, hb, h⟩)
  refine ⟨⟨(e, P, Q), hr⟩, mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr ?_⟩, rfl⟩
  intro r hj hu
  rcases (mem_filter.mp hj).2 with h | h
  · exact h.2 (mem_image_of_mem _ (mem_filter.mpr ⟨hu, h.1⟩))
  exact h.2 (mem_image_of_mem _ (mem_filter.mpr ⟨hu, h.1⟩))

theorem gap {K T d : ℕ} (ht : 0 < T) (low : G.Low T)
    (budget : 8*K*d ≤ Fintype.card E * T)
    (cap : ∀ c, (G.agenda group c).card ≤ d) :
    Gap (G.incidence group) K (Fintype.card E) := by
  classical
  intro U hu
  let heavy := univ.filter fun c => T ≤ (U.filter fun r => r.1 = c).card
  let bad := heavy.biUnion (G.agenda group)
  have lost : 8 * bad.card ≤ Fintype.card E := G.blocked group U hu ht budget cap heavy
    (fun _ hc => (mem_filter.mp hc).2)
  let live : Finset E := univ \ bad
  have light : ∀ v, group v ∉ heavy → (offered group U v).card ≤ T := fun v hv =>
    card_image_le.trans ((Nat.lt_of_not_ge (fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩))).le)
  choose label hlabel using (fun v => list_labels (T := T) (offered group U v))
  let ok := live.filter (G.Compatible group U)
  have paid : ok.card * 16 ≤ Fintype.card E := by
    apply G.rounding ht low label
    intro e he
    obtain ⟨hmem, a, ha, b, hb, h⟩ := mem_filter.mp he
    have clean := (mem_sdiff.mp hmem).2
    obtain ⟨i, hi⟩ := hlabel (G.u e) (light _ (fun hh => clean (mem_biUnion.mpr
      ⟨_, hh, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩))) a ha
    obtain ⟨j, hj⟩ := hlabel (G.v e) (light _ (fun hh => clean (mem_biUnion.mpr
      ⟨_, hh, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩))) b hb
    exact ⟨i, j, by rwa [hi, hj]⟩
  have miss := G.missed group U (live.filter fun e => ¬G.Compatible group U e)
    (fun _ he => (mem_filter.mp he).2)
  have tot : Fintype.card E ≤ live.card + bad.card := card_univ.symm.le.trans card_le_card_sdiff_add_card
  have eq := filter_card_add_filter_neg_card_eq_card (s := live) (G.Compatible group U)
  change ok.card + _ = _ at eq
  omega

omit [DecidableEq Y] [Fintype C] in
theorem choices_bound {h : ℕ} (size : ∀ c, (univ.filter fun v => group v = c).card ≤ h)
    (c : C) : Fintype.card ({v // group v = c} → Y) ≤ Fintype.card Y ^ h := by
  rw [Fintype.card_fun, Fintype.card_subtype]
  exact Nat.pow_le_pow_right Fintype.card_pos (size c)

omit [DecidableEq Y] in
theorem rows_bound {h : ℕ} (size : ∀ c, (univ.filter fun v => group v = c).card ≤ h) :
    Fintype.card (Row group Y) ≤ Fintype.card C * (Fintype.card Y ^ h) := by
  rw [Fintype.card_sigma]
  simpa using sum_le_card_nsmul univ
    (fun c => Fintype.card ({v // group v = c} → Y)) (Fintype.card Y ^ h)
    (fun c _ => choices_bound group size c)

omit [Fintype E] [DecidableEq E] in
theorem width_bound {h : ℕ} (size : ∀ c, (univ.filter fun v => group v = c).card ≤ h)
    (j : G.Rect) : (G.incidence group j).card ≤ 2 * (Fintype.card Y ^ h) := by
  let bag (c : C) := (univ : Finset (Row group Y)).filter fun r => r.1 = c
  have hb : ∀ c, (bag c).card ≤ Fintype.card Y ^ h := by
    intro c
    let r (x : {v // group v = c} → Y) : Row group Y := ⟨c, x⟩
    have bound := (card_image_le (f := r) (s := univ)).trans
      (card_univ.le.trans (choices_bound group size c))
    refine le_trans (card_le_card ?_) bound
    rintro ⟨d, y⟩ hy
    have hd : d = c := (mem_filter.mp hy).2
    subst d
    exact mem_image_of_mem r (mem_univ y)
  let u := group (G.u j.val.1)
  let v := group (G.v j.val.1)
  rw [two_mul]
  refine le_trans (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (hb u) (hb v)))
  intro r hr
  rcases (mem_filter.mp hr).2 with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.1⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h.1⟩)

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Inhabited Y] in
theorem terms_bound : Fintype.card G.Rect ≤ Fintype.card E * 4^Fintype.card Y := by
  have ct := Fintype.card_le_of_injective (fun j : G.Rect => j.val) Subtype.val_injective
  simp only [Fintype.card_prod, Fintype.card_finset, ← mul_pow, Nat.reduceMul] at ct
  exact ct

omit [DecidableEq E] in
theorem degree_bound {d : ℕ} (cap : ∀ c, (G.agenda group c).card ≤ d)
    (r : Row group Y) : (univ.filter fun j => r ∈ G.incidence group j).card ≤
       d * 4^Fintype.card Y := by
  let pool := G.agenda group r.1 ×ˢ (univ : Finset (Finset Y × Finset Y))
  have hp : pool.card ≤ d * 4^Fintype.card Y := by
    simp only [pool, card_product, card_univ, Fintype.card_prod, Fintype.card_finset,
      ← mul_pow, Nat.reduceMul]
    exact Nat.mul_le_mul_right _ (cap r.1)
  refine le_trans (card_le_card_of_injOn (fun j : G.Rect => j.val) ?_
    Subtype.val_injective.injOn) hp
  intro j hj
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
  exact (mem_filter.mp (mem_filter.mp hj).2).2.imp (fun h => h.1.symm) (fun h => h.1.symm)

end Game
end UniformBarrier
