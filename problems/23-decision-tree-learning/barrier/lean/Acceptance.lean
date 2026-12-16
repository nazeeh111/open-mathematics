import Barrier

/-! An independent type check. This file expands the two value conditions,
the balanced explicit-tree claims and the raw coordinate bound. -/

open Finset UniformBarrier

set_option synthInstance.maxSize 4096

example {V E Y : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] (I : Game V E Y)
    {m k h K T b B l p t u W D n r : ℕ}
    (vertices : 0 < Fintype.card V) (edges : 0 < Fintype.card E)
    (samples : 0 < m) (listThreshold : 0 < T)
    (listLength : 0 < l) (strength : 0 < b)
    (partition : 3 * Fintype.card V ≤ k * h)
    (countGroups : m = Fintype.card V * 4 * t)
    (countLabels : m = 32 * T^2 * 4 * u)
    (groupsTail : 24 * k ≤ 2^(h*t))
    (labelsTail : 24 * (Fintype.card Y)^(3 * Fintype.card V) ≤ 2^u)
    (highDegree : 8 * K * (16*t*h) ≤ m * T)
    (slots : k * (Fintype.card Y)^h * 2^b ≤ p * B)
    (guards : 2 * (m * 4^(Fintype.card Y)) ≤ 2^B)
    (colors : 16*t*h * 4^(Fintype.card Y) ≤ 2^b * l)
    (support : (8*b+B) * (2 * (Fintype.card Y)^h) + B ≤ W)
    (heavy : D ≤ K * b)
    (auxiliary : 8 * D * l ≤ m)
    (exceptions : 4 * D * (16*t*h * 4^(Fintype.card Y)) ≤ m * h)
    (room : k * (Fintype.card Y)^h * (8*b) +
      (m * 4^(Fintype.card Y) * B + (k * (Fintype.card Y)^h * 2^b)^2) + 1 ≤ n)
    (exactSize : 2 * (2^(8*b*k+k) *
      (1 + W*(1 + 2*(Fintype.card Y)^h * 2^(8*b))^h)^(p*l)) ≤ n)
    (outputSize : 4 * n^r ≤ 2^D) (accuracy : 256 * 4 * 2^W < n) :
    0 < Fintype.card (Fin m → I.Draw) ∧
    ∃ (group : I.Clone → Fin k) (make : Game I.Clone (Fin m) Y → (Fin n → Bool) → Bool)
      (bad : Finset (Fin m → I.Draw)),
      (∀ c, (univ.filter fun z => group z = c).card ≤ h) ∧
      (∀ H : Game I.Clone (Fin m) Y, (∀ c, (H.agenda group c).card ≤ 16*t*h) →
        H.TreeGap (H.Low T) r n (make H)) ∧
      12 * bad.card ≤ Fintype.card (Fin m → I.Draw) ∧
      ∀ x ∉ bad, (∀ c, ((I.sample x).agenda group c).card ≤ 16*t*h) ∧
        let f := make (I.sample x)
        2 * (univ.filter fun y => f y = true).card = 2^n ∧
        ((∃ a : V → Y, ∀ e, I.accepts e (a (I.u e)) (a (I.v e)) = true) →
          ∃ H : UniformBarrier.Tree (Fin n), H.leaves ≤ n ∧ ∀ y, H.run y = f y) ∧
        ((∀ a : V → Y,
          (univ.filter fun e => I.accepts e (a (I.u e)) (a (I.v e))).card *
            (32*T^2) ≤ Fintype.card E) →
          ∀ H : UniformBarrier.Tree (Fin n), H.leaves ≤ n^r →
            256 * 2^n < n * (univ.filter fun y => (H.run y != f y) = true).card) :=
  I.sampled_gap vertices edges samples listThreshold listLength strength partition
    countGroups countLabels groupsTail labelsTail highDegree slots guards colors
    support heavy auxiliary exceptions room exactSize outputSize accuracy

example {V E Y : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] (I : Game V E Y)
    {m k h K T b B l p t u W D n r a w v : ℕ}
    (vertices : 0 < Fintype.card V) (edges : 0 < Fintype.card E)
    (samples : 0 < m) (listThreshold : 0 < T)
    (listLength : 0 < l) (strength : 0 < b)
    (partition : 3 * Fintype.card V ≤ k * h)
    (countGroups : m = Fintype.card V * 4 * t)
    (countLabels : m = 32 * T^2 * 4 * u)
    (groupsTail : 24 * k ≤ 2^(h*t))
    (labelsTail : 24 * (Fintype.card Y)^(3 * Fintype.card V) ≤ 2^u)
    (highDegree : 8 * K * (16*t*h) ≤ m * T)
    (slots : k * (Fintype.card Y)^h * 2^b ≤ p * B)
    (guards : 2 * (m * 4^(Fintype.card Y)) ≤ 2^B)
    (colors : 16*t*h * 4^(Fintype.card Y) ≤ 2^b * l)
    (support : (8*b+B) * (2 * (Fintype.card Y)^h) + B ≤ W)
    (heavy : D ≤ K * b)
    (auxiliary : 8 * D * l ≤ m)
    (exceptions : 4 * D * (16*t*h * 4^(Fintype.card Y)) ≤ m * h)
    (room : k * (Fintype.card Y)^h * (8*b) +
      (m * 4^(Fintype.card Y) * B + (k * (Fintype.card Y)^h * 2^b)^2) + 1 ≤ n)
    (exactSize : 2 * (2^(8*b*k+k) *
      (1 + W*(1 + 2*(Fintype.card Y)^h * 2^(8*b))^h)^(p*l)) ≤ n)
    (outputSize : 4 * n^r ≤ 2^D) (accuracy : 256 * 4 * 2^W < n)
    (holdout : n = 16*v) (supply : 24 * Fintype.card (Fin m → I.Draw) ≤ 2^w)
    (enum : Fin (Fintype.card (Fin m → I.Draw)) ≃ (Fin m → I.Draw)) :
    0 < Fintype.card (Game.Bits w a n v) ∧
    ∃ (group : I.Clone → Fin k) (make : Game I.Clone (Fin m) Y → (Fin n → Bool) → Bool),
      (∀ c, (univ.filter fun z => group z = c).card ≤ h) ∧
      Game.Encodes group T r (16*t*h) make ∧
      ∀ L : ((Fin n → Bool) → Bool) → Fin (2^a) → UniformBarrier.Tree (Fin n),
        (∀ f : (Fin n → Bool) → Bool,
          2 * (univ.filter fun y => f y = true).card = 2^n →
          (∃ H : UniformBarrier.Tree (Fin n), H.leaves ≤ n ∧ ∀ y, H.run y = f y) →
          2 * Fintype.card (Fin (2^a)) ≤ 3 * (univ.filter fun seed =>
            n * (univ.filter fun y => ((L f seed).run y != f y) = true).card ≤ 2^n).card) →
        (∀ f seed, (L f seed).leaves ≤ n^r) →
        let procedure := Coins.run (R := 2^w) (I.sample_pos edges) enum
          (Validation.accepts (t := v) L (fun x => make (I.sample x)))
        ((∃ label : V → Y, ∀ e, I.accepts e (label (I.u e)) (label (I.v e)) = true) →
          2 * Fintype.card (Game.Bits w a n v) ≤
          3 * (univ.filter fun seed => procedure seed = true).card) ∧
        ((∀ label : V → Y,
          (univ.filter fun e => I.accepts e (label (I.u e)) (label (I.v e))).card *
            (32*T^2) ≤ Fintype.card E) →
          3 * (univ.filter fun seed => procedure seed = true).card ≤
          Fintype.card (Game.Bits w a n v)) :=
  I.fair_decision (a := a) vertices edges samples listThreshold listLength strength partition
    countGroups countLabels groupsTail labelsTail highDegree slots guards colors
    support heavy auxiliary exceptions room exactSize outputSize accuracy holdout supply enum

/-- Parameters and dimension are chosen uniformly in the game of size N. -/
example (r q : ℕ) (hq : 2 ≤ q) :
    ∃ b t n₀, 0 < b ∧ 0 < t ∧ 0 < n₀ ∧ ∀ N, n₀ ≤ N →
    ∃ k h n v, (∃ e : ℕ, n = 2^e) ∧ n = 16*v ∧
      Nat.log 2 n * Nat.log 2 N ≤ 400*q*b*N ∧
      ∀ {X Z Y : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
        [Fintype Y] [DecidableEq Y] [Inhabited Y] (I : Game X Z Y),
        Fintype.card X = N → Fintype.card Y = q → ∀ me : 0 < Fintype.card Z,
        let m := Fintype.card X * 4 * t
        let T := 128 * (32 * (r + 1))
        let w := Nat.clog 2 (24 * Fintype.card (Fin m → I.Draw))
        ∀ (a : ℕ) (enum : Fin (Fintype.card (Fin m → I.Draw)) ≃ (Fin m → I.Draw)),
          0 < Fintype.card (Game.Bits w a n v) ∧
          ∃ (group : I.Clone → Fin k) (make : Game I.Clone (Fin m) Y → (Fin n → Bool) → Bool),
            (∀ c, (univ.filter fun z => group z = c).card ≤ h) ∧
            Game.Encodes group T r (16*t*h) make ∧
            ∀ L : Validation.Learner n (Fin (2^a)), Validation.Learns L → Validation.Capped L r →
              let test := Coins.run (R := 2^w) (I.sample_pos me) enum
                (Validation.accepts (t := v) L (fun x => make (I.sample x)))
              (I.Solved → 2 * Fintype.card (Game.Bits w a n v) ≤
                3 * (univ.filter fun seed => test seed = true).card) ∧
              (I.Tiny T → 3 * (univ.filter fun seed => test seed = true).card ≤
                Fintype.card (Game.Bits w a n v)) :=
  Game.large_decision r q hq

/-- The final quantifiers also require a grouping and a legal implementation.
They apply to every choice meeting the checked public recipe. -/
example (r q : ℕ) (hq : 2 ≤ q) :
    ∃ b t n₀, 0 < b ∧ 0 < t ∧ 0 < n₀ ∧ ∀ N, n₀ ≤ N →
    ∃ k h B p n v, (∃ e : ℕ, n = 2^e) ∧ n = 16*v ∧
      Nat.log 2 n * Nat.log 2 N ≤ 400*q*b*N ∧
      ∀ {X Z Y : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
        [Fintype Y] [DecidableEq Y] [Inhabited Y] (I : Game X Z Y),
        Fintype.card X = N → Fintype.card Y = q → ∀ me : 0 < Fintype.card Z,
        (∃ group : I.Clone → Fin k, ∀ j, (univ.filter fun x => group x = j).card ≤ h) ∧
        ∀ group : I.Clone → Fin k, (∀ j, (univ.filter fun x => group x = j).card ≤ h) →
          let m := Fintype.card X * 4 * t
          let T := 128 * (32 * (r + 1))
          let w := Nat.clog 2 (24 * Fintype.card (Fin m → I.Draw))
          let Encoder := Game I.Clone (Fin m) Y → (Fin n → Bool) → Bool
          let valid := fun make : Encoder => ∀ H : Game I.Clone (Fin m) Y,
            (∀ j, (H.agenda group j).card ≤ 16*t*h) → H.Uses group b B p h (make H)
          (∃ make : Encoder, valid make) ∧
          ∀ make : Encoder, valid make →
            ∀ (a : ℕ) (enum : Fin (Fintype.card (Fin m → I.Draw)) ≃ (Fin m → I.Draw)),
              0 < Fintype.card (Game.Bits w a n v) ∧
              ∀ L : Validation.Learner n (Fin (2^a)), Validation.Learns L → Validation.Capped L r →
                let test := Coins.run (R := 2^w) (I.sample_pos me) enum
                  (Validation.accepts (t := v) L (fun x => make (I.sample x)))
                (I.Solved → 2 * Fintype.card (Game.Bits w a n v) ≤
                  3 * (univ.filter fun seed => test seed = true).card) ∧
                (I.Tiny T → 3 * (univ.filter fun seed => test seed = true).card ≤
                  Fintype.card (Game.Bits w a n v)) :=
  Game.uniform_reduction r q hq

example {I : Type} [Fintype I] [DecidableEq I] {D W : ℕ} (f : Input I → Bool)
    (locality : ∀ y, f y = true → ∃ S : Finset I, S.card ≤ W ∧
      ∀ z, (∀ i ∈ S, z i = y i) → f z = true)
    (zeros : Fintype.card (Input I) ≤ 2 * (univ.filter fun x => f x = false).card)
    (H : UniformBarrier.Tree I) (cap : 4 * H.leaves ≤ 2^D)
    (small : 4 * (univ.filter fun x => (H.run x != f x) = true).card * 2^W <
       Fintype.card (Input I)) :
    ∃ x, H.run x = false ∧ (H.tested x).card ≤ D ∧
      ∀ y, (∀ i ∈ H.tested x, y i = x i) → f y = false :=
  shallow_certificate locality zeros H cap small

/-- Expand the public conditions, the output bit and the underlying
event test in three checks. This avoids unfolding the decision procedure
for equality on dependent slot types during the type comparison. -/
example {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] (I : Game V E Y)
    {k b B p h n : ℕ} (group : V → Fin k) (g : Input (Fin n) → Bool) :
    I.Uses group b B p h g ↔
    ∃ order : LinearOrder (Slot (Game.Row group Y) b),
      letI := order
      ∃ (color : Input (Block b) → Color b) (standard : Color b → Input (Block b))
        (c : I.Rect → Game.Row group Y → Color b)
        (partition : Slot (Game.Row group Y) b → Fin p)
        (ix : Padded (I.Raw group B b) (I.Extra group B b n) ≃ Fin n),
        (∀ P : Finset (Block b), P.card ≤ b →
          ∀ x : Input (Block b), ∀ u : Color b, ∃ y, (∀ i ∈ P, y i = x i) ∧ color y = u) ∧
        (∀ u, color (standard u) = u) ∧
        (∀ s, (contents (I.incidence group) c s).card ≤ h) ∧
        (∀ j, (univ.filter fun s => partition s = j).card ≤ B) ∧
        g = I.answer group c partition color standard ix h :=
  Iff.rfl

example {V E Y X : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] [Fintype X] [DecidableEq X]
    (I : Game V E Y) {k b B p h n : ℕ} (group : V → Fin k)
    [LinearOrder (Slot (Game.Row group Y) b)]
    (c : I.Rect → Game.Row group Y → Color b) (partition : Slot (Game.Row group Y) b → Fin p)
    (χ : Input (Block b) → Color b) (base : Color b → Input (Block b))
    (ix : Padded (I.Raw group B b) X ≃ Fin n) (x : Input (Fin n)) :
    I.answer group c partition χ base ix h x =
      ((Public.layout (I.incidence group) c partition B).check χ base h
        (fun i => x (ix (.inl i))) != x (ix (.inr none))) :=
  rfl

example {R J E : Type} [DecidableEq R] [Fintype J] [DecidableEq E] {b : ℕ}
    (G : UniformBarrier.System R J E b) (χ : Input (Block b) → Color b)
    (base : Color b → Input (Block b)) (h : ℕ) (x : Input (Wire R E b)) :
    G.check χ base h x = true ↔
    ∃ j : J, (∀ r ∈ G.members j, χ (fun i => x (.inl (r,i))) = G.color j r) ∧
      ((G.members j).filter fun r =>
        (fun i => x (.inl (r,i))) ≠ base (G.color j r)).card ≤ h ∧
      ∀ e ∈ G.aux j, x (.inr e) = G.value j e :=
  (congrArg (fun f => f x = true) (G.check_eq χ base h)).to_iff.trans
    (G.oracle_spec χ base h x)

/-- The search checks representatives on actual runs. On return the
tested coordinates with the representative's values force zero. -/
example {R J E : Type} [DecidableEq R] [Fintype J] [DecidableEq E] {b : ℕ}
    (G : UniformBarrier.System R J E b) (χ : Input (Block b) → Color b)
    (base : Color b → Input (Block b)) (h : ℕ) (ok : ∀ u, χ (base u) = u)
    (t : UniformBarrier.Tree (Wire R E b)) (d : ℕ) :
    (∃ y, y ∈ G.search χ base h t d) ↔
    ∃ x, t.run x = false ∧ (t.tested x).card ≤ d ∧
      ∀ z, (∀ i ∈ t.tested x, z i = x i) → G.check χ base h z = false :=
  G.found_iff χ base h ok t d


/-- info: 'UniformBarrier.System.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.extract

/-- info: 'UniformBarrier.System.no_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.no_result

/-- info: 'UniformBarrier.System.mem_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.mem_search

/-- info: 'UniformBarrier.System.found_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.found_iff

/-- info: 'UniformBarrier.System.clean_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.clean_iff

/-- info: 'UniformBarrier.Tree.reps_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms UniformBarrier.Tree.reps_count

/-- info: 'UniformBarrier.Tree.reps_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Tree.reps_cover

/-- info: 'UniformBarrier.Game.uniform_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.uniform_reduction

/-- info: 'UniformBarrier.Game.validate_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.validate_public

/-- info: 'UniformBarrier.Game.fresh_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.fresh_tables

/-- info: 'UniformBarrier.Game.all_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.all_tables

/-- info: 'UniformBarrier.Game.explicit_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.explicit_gap

/-- info: 'UniformBarrier.Public.properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Public.properties

/-- info: 'UniformBarrier.System.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.check_eq

/-- info: 'UniformBarrier.Game.large_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.large_decision

/-- info: 'UniformBarrier.Bounds.scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Bounds.scaling

/-- info: 'UniformBarrier.Game.fair_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.fair_decision

/-- info: 'UniformBarrier.Game.decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.decision

/-- info: 'UniformBarrier.Coins.multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Coins.multiplicity

/-- info: 'UniformBarrier.Validation.accept_yes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Validation.accept_yes

/-- info: 'UniformBarrier.Validation.accept_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Validation.accept_no

/-- info: 'UniformBarrier.Game.sampled_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.sampled_gap

/-- info: 'UniformBarrier.Sampling.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Sampling.many

/-- info: 'UniformBarrier.Game.sample_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.sample_good

/-- info: 'UniformBarrier.Game.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.reduction

/-- info: 'UniformBarrier.Game.balanced_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.Game.balanced_gap

/-- info: 'UniformBarrier.realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.realization

/-- info: 'UniformBarrier.System.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.upper

/-- info: 'UniformBarrier.System.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.System.lower

/-- info: 'UniformBarrier.shallow_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.shallow_certificate

/-- info: 'UniformBarrier.DenseOne.reject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.DenseOne.reject

/-- info: 'UniformBarrier.padded_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.padded_lower

/-- info: 'UniformBarrier.exact_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.exact_balance

/-- info: 'UniformBarrier.row_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniformBarrier.row_table
