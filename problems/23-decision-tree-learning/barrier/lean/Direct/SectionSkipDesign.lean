import Direct.SectionSkipRequests
import Direct.SectionPriceSamples

/-!
# A deterministic membership learner with public samples

Choose four reusable samples before seeing the target. The logical rule,
its tree, its groups, the actual comparison tree and all the answers
supplied virtually occur only in the proof. The executable membership
procedure receives the public budgets, samples and a Boolean oracle.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

structure Samples (I : Type) where
  e : ℕ
  a : ℕ
  m : ℕ
  n : ℕ
  edges : Fin e → Input I
  anchors : Fin a → Input (I ⊕ I)
  masks : Fin m → Input (I ⊕ I)
  costs : Fin n → Input I

def activityFloor (q b Δ : ℕ) (ε : ℚ) := recordRate Δ (threshold (q*b) ε)

variable {I J : Type} [Fintype I] [LinearOrder I] {P : Samples I}
    {s q b Δ : ℕ} {ε : ℚ} {f g : Input I → Bool}

def order (I : Type) [Fintype I] [LinearOrder I] : List I := univ.sort (· ≤ ·)

def Samples.data (P : Samples I) (q b Δ : ℕ) (ε : ℚ) : Lists I :=
  Price.faceData P.edges P.anchors P.masks (order I) b (Δ*b) (activityFloor q b Δ ε)

def Samples.requests (P : Samples I) (q b Δ : ℕ) (ε : ℚ) : Requests I :=
  reads P.edges P.anchors P.masks (order I) b (activityFloor q b Δ ε)

def Samples.learn (P : Samples I) (s q b Δ : ℕ) (ε : ℚ) (f : Input I → Bool) :
    DT I × List (Input I) :=
  consult (P.requests q b Δ ε) (P.data q b Δ ε) P.costs s q b Δ f

theorem Samples.call_limit (P : Samples I) (s q b Δ : ℕ) (ε : ℚ) (f : Input I → Bool) :
    (P.learn s q b Δ ε f).2.length ≤ (Fintype.card I + 1)*s :=
  consult_calls _ _ _ _ _ _ _ _

theorem Samples.replay (agree : ∀ x ∈ (P.learn s q b Δ ε f).2, f x = g x) :
    P.learn s q b Δ ε f = P.learn s q b Δ ε g :=
  consult_congr agree

structure Prepared (P : Samples I) (s q b Δ : ℕ) (ε : ℚ) : Prop where
  observed : Price.Ready P.edges P.anchors P.masks (order I)
    (q*b) b (Δ*b) (activityFloor q b Δ ε)
  fit : Direct.Fit.Regular P.costs (precision s ε)

/-- The number of words needed for each of the four roles. -/
def SampleBounds (P : Samples I) (s q b Δ : ℕ) (ε : ℚ) : Prop :=
  let τ := activityFloor q b Δ ε
  let n := Fintype.card I
  let m := Fintype.card (I ⊕ I)
  (P.e : ℚ) ≤ Price.sampleCap n (Price.edgeTolerance (q*b) b τ) ∧
  (P.a : ℚ) ≤ Price.sampleCap m (1 / 2^(6*(q*b)+1)) ∧
  (P.m : ℚ) ≤ Price.sampleCap m (Price.maskTolerance (q*b) b (Δ*b) τ) ∧
  (P.n : ℚ) ≤ Price.sampleCap n (precision s ε)

theorem exists_prepared (I : Type) [Fintype I] [LinearOrder I] (s q b Δ : ℕ) (pos : 0 < ε) :
    ∃ P : Samples I, Prepared P s q b Δ ε ∧ SampleBounds P s q b Δ ε := by
  have rate : 0 < activityFloor q b Δ ε := recordRate_pos (threshold_pos _ pos) _
  have all : (order I).toFinset = univ := sort_toFinset _ _
  obtain ⟨e, a, m, _, _, _, he, ha, hm, V, W, M, ready⟩ :=
    Price.exists_ready I all (q*b) b (Δ*b) rate
  obtain ⟨n, _, hn, C, reg⟩ := Direct.Fit.exists_regular_sample I (precision_pos s pos)
  exact ⟨⟨e, a, m, n, V, W, M, C⟩, ⟨ready, reg⟩, he, ha, hm, hn⟩

variable [DecidableEq J] [Fintype J] {G : J → Input I → Bool} {B : J → Finset I}
    {H : Input J → Bool}

/-- With a logical comparison of depth q, the same four samples work
for every actual face. The list bound is on the actual target. -/
theorem Prepared.correct (ready : Prepared P s q b Δ ε) (pos : 0 < ε)
    (raw : DT I) (size : raw.leaves ≤ s) (uses : Uses B G) (force : Forces B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (comp : ∀ x, raw.run x = H (fun j => G j x)) (up : Monotone H)
    (gatesUp : ∀ j, Monotone (G j)) (t : DT J) (tree : t.run = H) (dep : depth t ≤ q) :
    Accurate raw.run (q*b) s ε (P.learn s q b Δ ε raw.run) ∧
    ∀ F, ((P.data q b Δ ε raw.run F).length : ℚ) ≤
      Price.catalogueCap b (Δ*b) (activityFloor q b Δ ε) := by
  obtain ⟨v, _, eq, shallow⟩ := Depth.read_gates (B := B) (G := G) uses width t
  have same : v.run = raw.run := by
    funext x
    rw [eq, tree, comp]
  have depthBound := shallow.trans (Nat.mul_le_mul_right b dep)
  have mono := composite_mono comp up gatesUp
  have inc : Monotone v.run := same.symm ▸ mono
  have lists := ready.observed.catalogues inc depthBound
  have short := ready.observed.length inc depthBound
  rw [same] at lists short
  have replay : LocalReplay (P.requests q b Δ ε) (P.data q b Δ ε) :=
    reads_replay P.edges P.anchors P.masks (order I) b (Δ*b) _
  exact ⟨consult_bound replay pos ready.fit raw size uses force width degree comp up gatesUp
    t tree dep lists, short⟩

end Direct.Section.Skip
