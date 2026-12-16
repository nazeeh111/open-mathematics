import Barrier.Coins
import Barrier.Bounds

open Finset

namespace UniformBarrier.Game

open UniformBarrier.Validation
set_option synthInstance.maxSize 4096

variable {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] (G : Game V E Y)

/-- Any indexing of the independent draws may be used. The number of
sampler bits is fixed by the game and the number of draws. -/
def GivesTest (me : 0 < Fintype.card E) (r t k h n v : ℕ) : Prop :=
  let m := Fintype.card V*4*t
  let T := 128*(32*(r+1))
  let w := Nat.clog 2 (24 * Fintype.card (Fin m → G.Draw))
  ∀ (a : ℕ) (e : Fin (Fintype.card (Fin m → G.Draw)) ≃ (Fin m → G.Draw)),
    0 < Fintype.card (Bits w a n v) ∧
    ∃ (group : G.Clone → Fin k) (make : Game G.Clone (Fin m) Y → Input (Fin n) → Bool),
      (∀ c, (univ.filter fun z => group z = c).card ≤ h) ∧
      Encodes group T r (16*t*h) make ∧
      ∀ L : Learner n (Fin (2^a)), Learns L → Capped L r →
        (G.Solved → 2 * Fintype.card (Bits w a n v) ≤
          3 * count (Coins.run (R := 2^w) (G.sample_pos me) e
            (G.vote (v := v) make L))) ∧
        (G.Tiny T → 3 * count (Coins.run (R := 2^w) (G.sample_pos me) e
          (G.vote (v := v) make L)) ≤ Fintype.card (Bits w a n v))

theorem from_margins {r b t k h u B p W D n v : ℕ}
    (me : 0 < Fintype.card E)
    (ok : Bounds.Margins (Fintype.card V) (Fintype.card Y) r b t k h u B p W D n v) :
    G.GivesTest me r t k h n v := by
  intro a e
  exact G.fair_decision (a := a) ok.big me ok.positive (by omega : 0 < 128*(32*(r+1)))
    ok.scale ok.bits ok.partition rfl ok.values ok.groupsTail ok.labelsTail
    ok.budget ok.capacity ok.rare ok.room ok.width ok.mark ok.cost ok.allow
    ok.space ok.fit ok.clock ok.precision ok.steps (Nat.le_pow_clog (by decide) _) e

/-- Uniform asymptotic choice of learner dimension and all finite
margins. The sampled game has 4*t*N indexed constraints. The gap
on the original game depends on r alone, before choosing q. -/
theorem large_decision (r q : ℕ) (hq : 2 ≤ q) :
    ∃ b t N₀ : ℕ, 0 < b ∧ 0 < t ∧ 0 < N₀ ∧ ∀ N, N₀ ≤ N →
    ∃ k h n v, (∃ i : ℕ, n = 2^i) ∧ n = 16*v ∧
      Nat.log 2 n * Nat.log 2 N ≤ 400*q*b*N ∧
      ∀ {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        [Fintype Y] [DecidableEq Y] [Inhabited Y] (G : Game V E Y),
        Fintype.card V = N → Fintype.card Y = q →
        ∀ me : 0 < Fintype.card E, G.GivesTest me r t k h n v := by
  obtain ⟨b, t, N₀, hb, ht, cut, range⟩ := Bounds.scaling q r hq
  refine ⟨b, t, N₀, hb, ht, cut, ?_⟩
  intro N hN
  obtain ⟨k, h, u, B, p, W, D, n, v, ok⟩ := range N hN
  refine ⟨k, h, n, v, ok.binary, ok.steps, ok.bound, ?_⟩
  intro X F Z _ _ _ _ _ _ _ I hn hy me
  rw [← hn, ← hy] at ok
  exact I.from_margins me ok

end UniformBarrier.Game
