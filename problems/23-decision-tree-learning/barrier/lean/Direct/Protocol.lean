import Direct.Universe
import Direct.Finder

/-! One fixed public oracle per draw. The data prepared before the call
never require a satisfying assignment. After the call, enumerate the
actual output's leaves and verify candidate messages against all clauses. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped Classical
noncomputable section
namespace Direct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Natural-number margins, separated from all probabilistic and
combinatorial assertions. H is both the block length and alphabet size. -/
structure Parameters where
  N : ℕ
  g : ℕ
  H : ℕ
  len : ℕ
  a : ℕ
  h : ℕ
  u : ℕ
  T : ℕ
  j : ℕ
  Q : ℕ
  half : ℕ
  e : ℕ
  K : ℕ
  t : ℕ
  z : ℕ
  l : ℕ
  p : ℕ
  D : ℕ
  b : ℕ
  W : ℕ
  n : ℕ

namespace Parameters

variable (s : Parameters)

abbrev R := Row (Fin s.g) (Fin s.len) (Fin s.H)
abbrev Ω := Count.Draw (Fin s.N) (Fin s.g) (Fin s.H) (Fin s.len) (Fin s.H)
abbrev Vectors (m : ℕ) := (Fin m → Bit) → Fin s.N → Bit
abbrev Projector (m : ℕ) := Finset s.R → Fin m → Fin s.j → Bit

def rowBound := s.g * (s.len*s.H)
def names (c : ℕ) := (s.g * 2^(s.len*s.H) + 1)^s.z * (c+1)^s.z

structure Margins (c : ℕ) : Prop where
  positions : 0 < s.N
  alphabet : 0 < s.H
  sample : Count.Samples s.N s.g s.H s.len s.H s.a s.h s.u s.T s.j s.Q s.half
  paths : Count.Paths s.N s.H s.len s.a s.h s.u s.T s.j s.Q s.e s.K s.t s.z s.l
  capacity : s.rowBound ≤ s.p * s.D
  rare : 2 * s.names c ≤ 2^s.b
  space : s.rowBound*s.b + s.rowBound*s.rowBound + 1 ≤ s.n
  width : s.z * (s.len*s.H) * (s.b+s.D) ≤ s.W
  precision : 4 * 2^s.W < s.n
  fit : 2 * (2^(s.g*s.len) * (2^s.b*(1+s.W))^s.p) ≤ s.n

variable {s} {m c : ℕ} (E : s.Vectors m) (cs : Fin c → Clause (Fin m))

def Correctable : Prop :=
  ∀ erased : Finset (Fin s.N), erased.card ≤ s.e → ∀ v : Fin m,
    ∃ R : Finset (Fin s.N), R.card ≤ s.l ∧ (∀ i ∈ R, i ∉ erased) ∧
      ∀ x, x v = ∑ i ∈ R, E x i

abbrev instanceAt (d : s.Ω) := Count.sampled E d
abbrev Config (d : s.Ω) :=
  Pointer.Layout s.R ((instanceAt E d).Element cs s.z) s.p s.D s.b s.n

def good (d : s.Ω) := Count.Good s.a s.h s.u s.T s.j s.Q d

/-- Configuration and center matrices may be chosen in any public
order. An arbitrary default is allowed on bad draws and large row sets.
No condition on satisfiability occurs in this type. -/
structure Protocol where
  place : ∀ d : s.Ω, Config E cs d
  matrix : s.Ω → s.Projector m
  recipe : ∀ d, good d → ∀ U, U.card ≤ s.K →
    (instanceAt E d).Recipe s.l s.t U (matrix d U)

theorem count_rows : Fintype.card s.R = s.rowBound := by
  simp only [R,Row,Fintype.card_prod,Fintype.card_fin,rowBound]

theorem room (h : s.Margins c) (d : s.Ω) :
    2 * Fintype.card ((instanceAt E d).Element cs s.z) ≤ 2^s.b := by
  apply LE.le.trans _ h.rare
  apply Nat.mul_le_mul_left
  simpa only [Fintype.card_fin,names] using (instanceAt E d).universe_size cs s.z

theorem paths_on (h : s.Margins c) (d : s.Ω) (hd : good d) :
    (instanceAt E d).Links s.K s.e s.t s.j := by
  letI : NeZero s.N := ⟨h.positions.ne'⟩
  apply Count.links E d hd h.sample.colors
  simpa only [Fintype.card_fin] using h.paths

theorem prepare (h : s.Margins c) (code : Correctable E) :
    Nonempty (Protocol E cs) := by
  have place : ∀ d : s.Ω, Nonempty (Config E cs d) := by
    intro d
    apply Pointer.has_layout
    · rw [count_rows]; exact h.capacity
    · have := room E cs h d
      omega
    rw [count_rows]; exact h.space
  choose M valid using fun d : s.Ω => (instanceAt E d).has_valid s.j s.K s.l s.t
  refine ⟨⟨fun d => Classical.choice (place d),M,?_⟩⟩
  intro d hd U cost
  exact valid d U cost ((instanceAt E d).make_recipe code (paths_on E h d hd) U cost)

theorem bad_draws (h : s.Margins c) :
    12 * (univ.filter fun d : s.Ω => ¬ good d).card ≤ Fintype.card s.Ω := by
  letI : NeZero s.N := ⟨h.positions.ne'⟩
  letI : NeZero s.H := ⟨h.alphabet.ne'⟩
  apply Count.good_probability (p := s.half) h.sample.pos h.sample.colors
  · simpa only [Fintype.card_fin] using h.sample.half
  · simpa only [Fintype.card_fin] using h.sample.size
  · simpa only [Fintype.card_fin] using h.sample.freq
  · simpa only [Fintype.card_fin] using h.sample.color
  simpa only [Fintype.card_fin] using h.sample.table

namespace Protocol

variable {E cs} (π : Protocol E cs)

def oracle (d : s.Ω) := Pointer.oracle (π.place d) ((instanceAt E d).incidence cs s.z)

def investigate (d : s.Ω) (t : UniformBarrier.Tree (Fin s.n)) :=
  search cs (π.matrix d) (Pointer.recover (π.place d) t)

theorem balanced (d : s.Ω) :
    2 * (univ.filter fun x => π.oracle d x = true).card = 2^s.n :=
  Pointer.oracle_balanced _ _

theorem realizes (h : s.Margins c) (d : s.Ω) (sat : ∃ x, ∀ i, Sat (cs i) x) :
    ∃ t : UniformBarrier.Tree (Fin s.n), t.leaves ≤ s.n ∧ ∀ x, t.run x = π.oracle d x := by
  let G := instanceAt E d
  apply Pointer.oracle_small (π.place d) (G.incidence cs s.z)
    (G.frequency cs s.z) (W := s.W) _ (G.complete cs s.z sat)
  · simpa only [Fintype.card_fin] using h.fit
  simpa only [Fintype.card_fin] using h.width

theorem candidates_count (d : s.Ω) (t : UniformBarrier.Tree (Fin s.n)) :
    (trials (π.matrix d) (Pointer.recover (π.place d) t)).length = t.leaves * 2^s.j := by
  rw [trials_size,Pointer.recover_count]

/-- A single accurate output suffices on each good draw, regardless
of how the learner uses the oracle. The decoder does not observe
the truth of the formula, the event of accuracy or the good event. -/
theorem extract (h : s.Margins c) (sat : ∃ x, ∀ i, Sat (cs i) x)
    (d : s.Ω) (hd : good d) (t : UniformBarrier.Tree (Fin s.n))
    (size : 4*t.leaves ≤ 2^s.K) (acc : s.n * errors (π.oracle d) t ≤ 2^s.n) :
    (π.investigate d t).isSome = true := by
  let G := instanceAt E d
  obtain ⟨_,_,cover⟩ := G.complete cs s.z sat
  have live : ∀ j, (G.incidence cs s.z j).Nonempty := by
    intro j
    obtain ⟨r,_,hr⟩ := cover j
    exact ⟨r,hr⟩
  obtain ⟨U,hu,cost,meet⟩ := Pointer.oracle_extract (π.place d) (G.incidence cs s.z)
    (G.frequency cs s.z) (W := s.W) (by simpa only [Fintype.card_fin] using h.width)
    live (room E cs h d) h.precision t size acc
  obtain ⟨y,hy⟩ := G.recipe_solves cs U _ (π.recipe d hd U cost) h.paths.blockRoom
    h.paths.clauseRoom meet
  exact find_from cs _ _ U hu y hy

theorem verified (d : s.Ω) (t : UniformBarrier.Tree (Fin s.n)) {x}
    (found : π.investigate d t = some x) : ∀ i, Sat (cs i) x :=
  never_wrong _ _ _ found

end Protocol
end Parameters
end Direct
