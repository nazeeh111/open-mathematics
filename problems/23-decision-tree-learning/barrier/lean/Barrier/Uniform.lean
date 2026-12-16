import Barrier.Public

/-! The final guarantee quantifies over all legal public encodings.
No knowledge of a satisfying assignment or an optimal output is
required to check the layout conditions. -/

open Finset
namespace UniformBarrier.Game

open Validation
set_option synthInstance.maxSize 4096

variable {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] {k n : ℕ}

abbrev Extra (I : Game V E Y) (group : V → Fin k) (B b n : ℕ) :=
  Fin (n - (Fintype.card (I.Raw group B b) + 1))

/-- A checkable specification of the actual oracle. All choices refer
to the public rows and lists. The clock and soundness parameters, the
value of the game and the learner have no role in these tests. -/
def Uses (I : Game V E Y) (group : V → Fin k) (b B p h : ℕ)
    (g : Input (Fin n) → Bool) : Prop :=
  ∃ order : LinearOrder (Slot (Row group Y) b),
    letI := order
    ∃ (χ : Input (Block b) → Color b) (base : Color b → Input (Block b))
      (c : I.Rect → Row group Y → Color b)
      (cluster : Slot (Row group Y) b → Fin p)
      (ix : Padded (I.Raw group B b) (I.Extra group B b n) ≃ Fin n),
      (∀ S : Finset (Block b), S.card ≤ b →
        ∀ x : Input (Block b), ∀ u : Color b, ∃ y, Agrees S y x ∧ χ y = u) ∧
      (∀ u, χ (base u) = u) ∧
      (∀ s, (contents (I.incidence group) c s).card ≤ h) ∧
      (∀ i, (univ.filter fun s => cluster s = i).card ≤ B) ∧
      g = I.answer group c cluster χ base ix h

variable {N r b t h u B p W D v : ℕ}

theorem fresh_tables (I : Game V (Fin (N*4*t)) Y) (group : V → Fin k)
    (good : Bounds.Margins N (Fintype.card Y) r b t k h u B p W D n v)
    (size : ∀ j, (univ.filter fun x => group x = j).card ≤ h)
    (cap : ∀ j, (I.agenda group j).card ≤ 16*t*h) :
    ∃ g : Input (Fin n) → Bool, I.Uses group b B p h g := by
  obtain ⟨χ, base, fill, normal⟩ := code_and_base b
  obtain ⟨c, limit⟩ := assign_colors (I.incidence group) good.scale
    (I.degree_bound group cap) good.room
  have rows := (rows_bound (Y := Y) group size).trans
    (Nat.mul_le_mul_right _ (Fintype.card_fin k).le)
  have space : Fintype.card (Slot (Row group Y) b) ≤ p*B := by
    simpa only [Slot, Color, Fintype.card_prod, Fintype.card_fin] using
      (Nat.mul_le_mul_right (2^b) rows).trans good.capacity
  obtain ⟨cluster, bound⟩ := Layout.clusters B space
  have dim := I.dimension group (k := k) (Fintype.card_fin k).le size B b
  rw [Fintype.card_fin] at dim
  have free : Fintype.card (I.Raw group B b) + 1 ≤ n :=
    (Nat.add_le_add_right dim 1).trans good.space
  have count : Fintype.card (Padded (I.Raw group B b) (I.Extra group B b n)) = n := by
    simp only [Padded, Fintype.card_sum, Fintype.card_option, Extra, Fintype.card_fin] at free ⊢
    omega
  let ix := Fintype.equivFinOfCardEq count
  let labels := Fintype.equivFin (Slot (Row group Y) b)
  letI ord : LinearOrder (Slot (Row group Y) b) := LinearOrder.lift' labels labels.injective
  exact ⟨I.answer group c cluster χ base ix h, ord, χ, base, c, cluster, ix,
    fill, normal, limit, bound, rfl⟩

theorem all_tables (I : Game V (Fin (N*4*t)) Y) (group : V → Fin k)
    (good : Bounds.Margins N (Fintype.card Y) r b t k h u B p W D n v)
    (size : ∀ j, (univ.filter fun x => group x = j).card ≤ h)
    (cap : ∀ j, (I.agenda group j).card ≤ 16*t*h)
    {g : Input (Fin n) → Bool} (tables : I.Uses group b B p h g) :
    I.TreeGap (I.Low (128*(32*(r+1)))) r n g := by
  obtain ⟨order, χ, base, c, cluster, ix, fill, normal, limit, bound, rfl⟩ := tables
  letI := order
  exact I.explicit_gap group c cluster χ base ix (K := 32*(r+1)*k)
    size cap fill normal limit bound (by simpa using good.positive)
    (by omega) good.scale good.bits (by simpa using good.budget)
    (by simpa using good.rare) good.width good.mark (by simpa using good.cost)
    (by simpa using good.allow) good.fit good.clock good.precision

/-- An encoder is tested only against public, local data on the
sampled game. The obligation is empty when the incidence cap fails. -/
def Follows {m : ℕ} (group : V → Fin k) (b B p t h : ℕ)
    (make : Game V (Fin m) Y → Input (Fin n) → Bool) : Prop :=
  ∀ I : Game V (Fin m) Y, (∀ j, (I.agenda group j).card ≤ 16*t*h) →
    I.Uses group b B p h (make I)

theorem construct (group : V → Fin k)
    (good : Bounds.Margins N (Fintype.card Y) r b t k h u B p W D n v)
    (size : ∀ j, (univ.filter fun x => group x = j).card ≤ h) :
    ∃ make : Game V (Fin (N*4*t)) Y → Input (Fin n) → Bool, Follows group b B p t h make := by
  have one : ∀ I : Game V (Fin (N*4*t)) Y, ∃ g : Input (Fin n) → Bool,
      (∀ j, (I.agenda group j).card ≤ 16*t*h) → I.Uses group b B p h g := by
    intro I
    by_cases cap : ∀ j, (I.agenda group j).card ≤ 16*t*h
    · obtain ⟨g, hg⟩ := I.fresh_tables group good size cap
      exact ⟨g, fun _ => hg⟩
    exact ⟨fun _ => false, fun h => (cap h).elim⟩
  choose make hm using one
  exact ⟨make, hm⟩

variable (G : Game V E Y)

/-- Fair seeds for the two-call validation procedure. The sampler can
use any enumeration of the ideal draw space. -/
def Reliable (me : 0 < Fintype.card E) (r v : ℕ) {m : ℕ}
    (make : Game G.Clone (Fin m) Y → Input (Fin n) → Bool) : Prop :=
  let T := 128*(32*(r+1))
  let w := Nat.clog 2 (24 * Fintype.card (Fin m → G.Draw))
  ∀ (a : ℕ) (e : Fin (Fintype.card (Fin m → G.Draw)) ≃ (Fin m → G.Draw)),
    0 < Fintype.card (Bits w a n v) ∧
    ∀ L : Learner n (Fin (2^a)), Learns L → Capped L r →
      (G.Solved → 2 * Fintype.card (Bits w a n v) ≤
        3 * count (Coins.run (R := 2^w) (G.sample_pos me) e (G.vote (v := v) make L))) ∧
      (G.Tiny T → 3 * count (Coins.run (R := 2^w) (G.sample_pos me) e
        (G.vote (v := v) make L)) ≤ Fintype.card (Bits w a n v))

theorem validate_public (me : 0 < Fintype.card E)
    (good : Bounds.Margins (Fintype.card V) (Fintype.card Y) r b t k h u B p W D n v)
    (group : G.Clone → Fin k)
    (size : ∀ j, (univ.filter fun x => group x = j).card ≤ h)
    (make : Game G.Clone (Fin (Fintype.card V*4*t)) Y → Input (Fin n) → Bool)
    (spec : Follows group b B p t h make) : G.Reliable me r v make := by
  let m := Fintype.card V*4*t
  let T := 128*(32*(r+1))
  have ht : 0 < T := by unfold T; omega
  obtain ⟨bad, small, onGood⟩ := G.sample_good group (m := m) ht good.big me size
    rfl good.values (by simpa using good.groupsTail) good.labelsTail
  have both : ∀ x ∉ bad, G.TreeGap (G.Tiny T) r n (make (G.sample x)) := by
    intro x hx
    obtain ⟨cap,sat,low⟩ := onGood x hx
    obtain ⟨bal,up,down⟩ := (G.sample x).all_tables group good size cap (spec _ cap)
    exact ⟨bal, fun h => up (sat h), fun h => down (low h)⟩
  intro a e
  refine ⟨Fintype.card_pos, ?_⟩
  intro L learns capped
  let F := fun x : Fin m → G.Draw => make (G.sample x)
  constructor
  · intro sat
    apply Coins.common (G.sample_pos me) e _ (Nat.le_pow_clog (by decide) _)
    apply accept_yes L F good.steps bad small
    intro x hx
    have ok := both x hx
    exact learns _ ok.1 (ok.2.1 sat)
  intro low
  apply Coins.rare (G.sample_pos me) e _ (Nat.le_pow_clog (by decide) _)
  apply accept_no L F good.steps bad small
  intro x hx seed
  exact (both x hx).2.2 low _ (capped (F x) seed)

/-- With fixed r and q, dimensions can be chosen using N alone. Every
permitted grouping has public implementations. Every such implementation
works, even when the membership queries are chosen adaptively. -/
theorem uniform_reduction (r q : ℕ) (hq : 2 ≤ q) :
    ∃ b t N₀ : ℕ, 0 < b ∧ 0 < t ∧ 0 < N₀ ∧ ∀ N, N₀ ≤ N →
    ∃ k h B p n v, (∃ i : ℕ, n = 2^i) ∧ n = 16*v ∧
      Nat.log 2 n * Nat.log 2 N ≤ 400*q*b*N ∧
      ∀ {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype Y] [DecidableEq Y] [Inhabited Y] (G : Game V E Y),
        Fintype.card V = N → Fintype.card Y = q →
        ∀ me : 0 < Fintype.card E,
        (∃ group : G.Clone → Fin k, ∀ j, (univ.filter fun x => group x = j).card ≤ h) ∧
        ∀ group : G.Clone → Fin k, (∀ j, (univ.filter fun x => group x = j).card ≤ h) →
          let Enc := Game G.Clone (Fin (Fintype.card V * 4 * t)) Y → Input (Fin n) → Bool
          (∃ make : Enc, Follows group b B p t h make) ∧
          ∀ make : Enc, Follows group b B p t h make → G.Reliable me r v make := by
  obtain ⟨b, t, N₀, hb, ht, cut, range⟩ := Bounds.scaling q r hq
  refine ⟨b, t, N₀, hb, ht, cut, ?_⟩
  intro N hN
  obtain ⟨k, h, u, B, p, W, D, n, v, ok⟩ := range N hN
  refine ⟨k, h, B, p, n, v, ok.binary, ok.steps, ok.bound, ?_⟩
  intro X F Z _ _ _ _ _ _ _ I hn hy me
  rw [← hn, ← hy] at ok
  refine ⟨Layout.clusters h ((I.clone_count me).trans ok.partition), ?_⟩
  intro group size
  exact ⟨construct group ok size, I.validate_public me ok group size⟩

end UniformBarrier.Game
