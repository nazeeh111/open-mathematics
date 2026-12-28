import Direct.FairRate
import Direct.FairAmplify

/-!
A grid has h rows, each with h vertices. Only the edges between
different rows are represented, ordered by the row numbers. For the
lower bound the graph reader probes only the first two rows. For the
upper bound it may probe any edge, with arbitrary adaptivity.
-/
open UniformBarrier Finset
noncomputable section
namespace Direct.FairGrid
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 8000

abbrev Edge (h : ℕ) := {e : Probe.Edge h // e.1.1 < e.2.1}
abbrev Grid (h : ℕ) := Input (Edge h)

variable {I J : Type} {h N q s M : ℕ}

def solution (G : Grid h) (w : Fin h → Fin h) : Prop :=
  ∀ i j (lt : i < j), G ⟨((i,w i),(j,w j)),lt⟩ = true

def answers (q : ℕ) (f : Grid h → Input I → Bool) :=
  ∀ x, ∃ Q : UniformBarrier.Tree (Edge h), Read.height Q ≤ q ∧
    ∀ G, Q.run G = f G x

def project (G : Probe.Graph h) : Grid h := fun e => G e.val

def embed (G : Grid h) : Probe.Graph h :=
  fun e => if v : e.1.1 < e.2.1 then G ⟨e,v⟩ else false

theorem recover (G : Grid h) : project (embed G) = G := by
  funext e
  simp [project,embed,e.property]

def lift (c : I → J) : UniformBarrier.Tree I → UniformBarrier.Tree J
  | .leaf b => .leaf b
  | .ask i l r => .ask (c i) (lift c l) (lift c r)

theorem lift_height (c : I → J) (T : UniformBarrier.Tree I) :
    Read.height (lift c T) = Read.height T := by
  induction T with
  | leaf => rfl
  | ask _ _ _ u v => simp only [Read.height,lift,u,v]

theorem lift_run (c : I → J) (T : UniformBarrier.Tree I) (x : Input J) :
    (lift c T).run x = T.run (fun i => x (c i)) := by
  induction T with
  | leaf => rfl
  | ask _ _ _ u v => simp only [UniformBarrier.Tree.run,lift,u,v]

theorem certificate (G : Probe.Graph h) (t : UniformBarrier.Tree (Probe.Edge h)) :
    ∃ S : Finset (Probe.Edge h), S.card ≤ Read.height t ∧
      ∀ H, (∀ i ∈ S, H i = G i) → t.run H = t.run G := by
  induction t with
  | leaf b => exact ⟨∅,le_rfl,fun _ _ => rfl⟩
  | ask i l r ih it =>
    obtain ⟨L,ls,le⟩ := ih
    obtain ⟨R,rs,re⟩ := it
    rw [Read.height]
    cases e : G i
    · refine ⟨insert i L,(card_insert_le _ _).trans (by omega),?_⟩
      intro H same
      simpa [UniformBarrier.Tree.run,same i (mem_insert_self _ _),e] using
        le H (fun j h => same j (mem_insert_of_mem h))
    refine ⟨insert i R,(card_insert_le _ _).trans (by omega),?_⟩
    intro H same
    simpa [UniformBarrier.Tree.run,same i (mem_insert_self _ _),e] using
      re H (fun j h => same j (mem_insert_of_mem h))

theorem locality {f : Grid h → Input I → Bool} (p : answers q f) :
    Probe.Local (fun G => f (project G)) q := by
  intro G x
  obtain ⟨Q,cost,run⟩ := p x
  let a : Edge h → Probe.Edge h := Subtype.val
  obtain ⟨S,small,ok⟩ := certificate G (lift a Q)
  rw [lift_height] at small
  refine ⟨S,small.trans cost,?_⟩
  intro H same
  change f (project H) x = f (project G) x
  rw [←run,←run]
  simpa only [lift_run] using ok H same

theorem upper [DecidableEq I] [Fintype I] (large : 0 < h) (hm : 0 < M)
    (below : 4*M*q+h*h ≤ 2*M*(h*h)) (d : ℕ)
    {f : Grid h → Input I → Bool} (p : answers q f)
    (yes : ∀ G w, solution G w → Triples.Cheap (f G) s) (G : Grid h) :
    ∃ T : UniformBarrier.Tree I, T.leaves ≤ s^(3^(4*M*d)) ∧
      d * (univ.filter fun x => T.run x ≠ f G x).card ≤ Fintype.card (Input I) := by
  have complete (H : Probe.Graph h) (w) (e : Probe.Clique H w) :
      Triples.Cheap (f (project H)) s :=
    yes _ w (fun i j lt => e i j lt)
  simpa only [recover] using
    Triples.improve large hm below (locality p) complete (embed G) d (fun x => x)

def pair (h : ℕ) : Fin h × Fin h ≃ Fin (h*h) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin])

def first (big : 2 ≤ h) (i : Fin (h*h)) : Edge h :=
  let u := (pair h).symm i
  ⟨((⟨0,by omega⟩,u.1),(⟨1,by omega⟩,u.2)),by
    change (0:ℕ) < 1
    decide⟩

theorem present (big : 2 ≤ h) {G : Grid h} {w} (ok : solution G w) :
    ∃ i, G (first big i) = true := by
  let a : Fin h := ⟨0,by omega⟩
  let b : Fin h := ⟨1,by omega⟩
  refine ⟨pair h (w a,w b),?_⟩
  unfold first
  rw [Equiv.symm_apply_apply]
  exact ok a b (by change (0:ℕ) < 1; decide)

open RowPair
def family (big : 2 ≤ h) (q : ℕ) (G : Grid h) :=
  fixed (h*h) q (fun i => G (first big i))

theorem lower (A a : ℕ) :
    ∃ M L : ℕ, 2 ≤ M ∧ 2*M ≤ L ∧
    ∀ h q : ℕ, ∀ big : 2 ≤ h, L ≤ h*h → 2*M*(h*h) ≤ 4*M*q+h*h →
      Fintype.card (Space (h*h) q) ≤ h*h ∧
      Fintype.card (Space (h*h) q) ≤ 1 + (h*h).log2^2 ∧
      answers q (family big q) ∧
      (∀ G (x : Input (Coordinates (h*h) q)),
        family big q G (Option.elim · false x) ≠
        family big q G (Option.elim · true x)) ∧
      (∀ G w, solution G w → Triples.Cheap (family big q G) (2*(h*h))) ∧
      ∀ T : UniformBarrier.Tree (Space (h*h) q),
        2*A*(univ.filter fun x => T.run x ≠ family big q (fun _ => false) x).card +
          Fintype.card (Input (Space (h*h) q)) ≤ A * Fintype.card (Input (Space (h*h) q)) →
        (2*(h*h))^a < T.leaves := by
  obtain ⟨m,l,h1,h2,step⟩ := RowPair.uniform A a
  refine ⟨m,l,h1,h2,?_⟩
  intro h q big hl frac
  obtain ⟨⟨sz,probes,bal,small,hard⟩,logsize⟩ := step (h*h) q hl frac
  refine ⟨sz,logsize,?_,fun G x => bal (fun i => G (first big i)) x,?_,hard⟩
  · intro x
    obtain ⟨Q,cost,valid⟩ := probes x
    refine ⟨lift (first big) Q,by rwa [lift_height],?_⟩
    intro G
    rw [lift_run]
    exact valid _
  intro G w good
  exact small (fun i => G (first big i)) (present big good)

end Direct.FairGrid
