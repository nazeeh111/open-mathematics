import Barrier.Sampling
import Barrier.Validation

open Finset

namespace UniformBarrier.Game

open UniformBarrier.Validation
set_option synthInstance.maxSize 4096

variable {V E Y : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] [Inhabited Y] (G : Game V E Y)

abbrev Trials (A : Type) (m n v : ℕ) := (Fin m → G.Draw) × Validation.Pair A n v

def vote {m n v : ℕ} {A : Type} (make : Game G.Clone (Fin m) Y → Input (Fin n) → Bool)
    (L : Learner n A) (z : G.Trials A m n v) : Bool :=
  Validation.accepts L (fun x => make (G.sample x)) z

/-- Finite learner-to-decision implication. Choose a single encoder
before quantifying over the learner. On ideal independent draws the
two-call procedure has completeness at least 3/4 and false acceptance
at most 1/4. These are counts, not machine-time assertions. -/
theorem decision {A : Type} [Fintype A] [Nonempty A] {k h K T m t u b B l p W D n r v : ℕ}
    (nv : 0 < Fintype.card V) (me : 0 < Fintype.card E)
    (mp : 0 < m) (ht : 0 < T) (pl : 0 < l) (pb : 0 < b)
    (group_space : 3*Fintype.card V ≤ k*h)
    (loads : m = Fintype.card V*4*t) (values : m = (32*T^2)*4*u)
    (gc : 24*k ≤ 2^(h*t)) (vc : 24*(Fintype.card Y)^(3*Fintype.card V) ≤ 2^u)
    (budget : 8*K*(16*t*h) ≤ m*T)
    (capacity : k * (Fintype.card Y)^h * 2^b ≤ p*B)
    (rare : 2 * (m * 4^Fintype.card Y) ≤ 2^B)
    (room : (16*t*h)*4^Fintype.card Y ≤ 2^b*l)
    (width : (8*b+B)*(2*Fintype.card Y^h)+B ≤ W)
    (mark : D ≤ K*b) (cost : 8*D*l ≤ m)
    (allow : 4*D*((16*t*h)*4^Fintype.card Y) ≤ m*h)
    (space : rawCap k (Fintype.card Y) h m B b + 1 ≤ n)
    (fit : 2 * (2^(8*b*k+k) * (1+W*(1+2*Fintype.card Y^h*2^(8*b))^h)^(p*l)) ≤ n)
    (clock : 4*n^r ≤ 2^D) (precision : 256*4*2^W < n)
    (steps : n = 16*v) :
    0 < Fintype.card (G.Trials A m n v) ∧
    ∃ (group : G.Clone → Fin k) (make : Game G.Clone (Fin m) Y → Input (Fin n) → Bool),
      (∀ c, (univ.filter fun z => group z = c).card ≤ h) ∧
      Encodes group T r (16*t*h) make ∧
      ∀ L : Learner n A, Learns L → Capped L r →
        (G.Solved → 3 * Fintype.card (G.Trials A m n v) ≤
          4 * count (G.vote (v := v) make L)) ∧
        (G.Tiny T → 4 * count (G.vote (v := v) make L) ≤
          Fintype.card (G.Trials A m n v)) := by
  obtain ⟨pos, group, make, bad, size, encodes, small, onGood⟩ :=
    G.sampled_gap nv me mp ht pl pb group_space loads values gc vc budget capacity rare
      room width mark cost allow space fit clock precision
  letI : Nonempty (Fin m → G.Draw) := Fintype.card_pos_iff.mp pos
  refine ⟨Fintype.card_pos,group,make,size,encodes,?_⟩
  intro L learns capped
  let F := fun x => make (G.sample x)
  constructor
  · intro sat
    apply accept_yes L F steps bad small
    intro x hx
    have ok := (onGood x hx).2
    exact learns _ ok.1 (ok.2.1 sat)
  intro low
  apply accept_no L F steps bad small
  intro x hx a
  have ok := (onGood x hx).2
  exact ok.2.2 low (L (F x) a) (capped (F x) a)

end UniformBarrier.Game
