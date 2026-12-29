import Direct.CutBucket
import Mathlib.Data.Fintype.Option

/-!
# A fixed query set and an observation-only learner

A query is identified by a row, a sample index and either no flip or a
single bucket flip. Distinct indices may request the same oracle answer.
The observation table retains the original multiplicities.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket
open Direct.Budget

set_option maxHeartbeats 850000

variable {I J B L : Type} [Fintype B] [DecidableEq B]
  [Fintype J] [Fintype L]

def query (H : L → I → B) (base : J → Word B) (a : L) (j : J) : Option B → Word I
  | none => lift (H a) (base j)
  | some b => lift (H a) (flip b (base j))

def requested (H : L → I → B) (base : J → Word B) : Finset (Word I) :=
  univ.image (fun p : (L × J) × Option B => query H base p.1.1 p.1.2 p.2)

theorem request_bound (H : L → I → B) (base : J → Word B) :
    (requested H base).card ≤ Fintype.card L * Fintype.card J * (Fintype.card B + 1) := by
  apply (card_image_le).trans
  simp [Fintype.card_prod,Fintype.card_option]

theorem requested_query (H : L → I → B) (base : J → Word B) (a : L) (j : J)
    (b : Option B) : query H base a j b ∈ requested H base :=
  mem_image.mpr ⟨((a,j),b),mem_univ _,rfl⟩

abbrev Answers (L J B : Type) := L → J → Option B → Bool

/-- Materialize a row-indexed table from one answer per distinct word. -/
def unpack (H : L → I → B) (base : J → Word B)
    (data : {x // x ∈ requested H base} → Bool) : Answers L J B :=
  fun a j b => data ⟨_,requested_query H base a j b⟩

def observedLabels (H : L → I → B) (base : J → Word B) (s : ℕ) (data : Answers L J B) :
    Scores I := fun C b =>
  median (fun a => s * count {j | lift (H a) (base j) ∈ C ∧ data a j none ≠ b})

def observedEdges (H : L → I → B) (base : J → Word B) (s : ℕ) (data : Answers L J B) :
    Measure I := fun C i =>
  median (fun a => s * count {j | lift (H a) (base j) ∈ C ∧
    data a j none ≠ data a j (some (H a i))})

variable [Fintype I] [DecidableEq I]

/-- Training takes a fixed batch, parameters and a table of answers, and
has no argument for evaluating the target on a new point. -/
def train (H : L → I → B) (base : J → Word B) (d l r T : ℕ)
    (data : Answers L J B) : OptionTree I :=
  let M := profile T r
  let s := resolution d l M * space I
  let q := 2*M^2 * Fintype.card J * space I
  let keep := head (observedEdges H base s data Set.univ) q
  if keep.card ≤ M then
    search (decideLeaf (observedLabels H base s data) (8*M*q)) d keep Set.univ r
  else none

/-- For every truthful table, even when duplicate queries are identified, the
returned tree is fresh, respects rank and depth, and has small uniform error. -/
theorem fixed_list [Nonempty J] [Nonempty L] {base : J → Word B} {H : L → I → B}
    {r d l T : ℕ} (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d)
    (collisions : CollisionBound H (profile T r + d))
    (bias : ParityBias base (resolution d l (profile T r)) (Fintype.card J))
    (t : Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ r)
    (data : {x // x ∈ requested H base} → Bool)
    (truth : ∀ x, data x = t.read x.val) :
    (requested H base).card ≤ Fintype.card L * Fintype.card J * (Fintype.card B + 1) ∧
    ∃ u : Budget.Tree I,
      train H base d l r T (unpack H base data) = some u ∧
      u.fresh ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ d ∧
      2^l * err t.read u.read Set.univ ≤ 2 * space I := by
  obtain ⟨size,u,ok,fresh,_,rank,depth,loss⟩ :=
    deterministic hd ht pd collisions bias t fr cap
  refine ⟨request_bound H base,u,?_,fresh,rank,depth,loss⟩
  have table : unpack H base data = (fun a j b => t.read (query H base a j b)) :=
    funext fun a => funext fun j => funext fun b => truth ⟨_,requested_query H base a j b⟩
  rw [table,train]
  split
  · exact ok
  · rename_i over
    exact (over size.le).elim

end Direct.Cut.Bucket
