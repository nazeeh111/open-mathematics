import Direct.SectionSkipAccess
import Direct.SectionSkipLearner

/-!
# Adaptive observation of a table of faces

The menu at a face depends on the target. Agreement on the requests
made at the faces of the first table suffices to reproduce that whole
table, including the optimizer's list of membership questions. Thus
the certificate procedure applies to data discovery as well as fitting.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Direct.Fit Repetition.Cut Repetition.Prune

variable {I J : Type} [LinearOrder I] {menus other : Face I → List (Finset I)}
    {q b Δ s n : ℕ} {F : Face I}

theorem table_replay (same : ∀ A ∈ table menus q F, menus A = other A) :
    table menus q F = table other q F := by
  induction q generalizing F with
  | zero => rfl
  | succ q ih =>
    have head := same F (table_self menus (q+1) F)
    rw [table, table, ← head]
    apply congrArg (List.cons F)
    apply List.flatMap_congr
    intro S mem
    apply List.flatMap_congr
    intro A hit
    apply ih
    intro H seen
    exact same H (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨S, mem,
      List.mem_flatMap.mpr ⟨A, hit, seen⟩⟩))

abbrev Lists (I : Type) := (Input I → Bool) → Face I → List (Finset I)
abbrev Requests (I : Type) := (Input I → Bool) → Face I → List (Input I)

def LocalReplay (requests : Requests I) (data : Lists I) : Prop :=
  ∀ f g F, (∀ x ∈ requests f F, f x = g x) → data f F = data g F

variable [Fintype I] {oracle : Requests I} {data : Lists I} {W : Fin n → Input I}

def demand (oracle : Requests I) (data : Lists I) (W : Fin n → Input I) (q b Δ : ℕ)
    (f : Input I → Bool) : List (Input I) :=
  let L := table (batchMenu (data f) b (Δ+1)) q blank
  L.flatMap (oracle f) ++ Fit.questions L W

def predict (data : Lists I) (W : Fin n → Input I) (q b Δ : ℕ)
    (f : Input I → Bool) : DT I :=
  Fit.learn (table (batchMenu (data f) b (Δ+1)) q blank) W (q*b) (2^(q*b)) f

theorem LocalReplay.total (r : LocalReplay oracle data) (W : Fin n → Input I) (q b Δ : ℕ) :
    Replays (demand oracle data W q b Δ) (predict data W q b Δ) := by
  intro f g agree
  let L := table (batchMenu (data f) b (Δ+1)) q blank
  have same : L = table (batchMenu (data g) b (Δ+1)) q blank := by
    apply table_replay
    intro A mem
    have eq := r f g A (fun x h =>
      agree x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨A, mem, h⟩)))
    rw [batchMenu, batchMenu, eq]
  have eq : Fit.answers (Fit.questions L W) f = Fit.answers (Fit.questions L W) g :=
    List.map_congr_left fun x h =>
      congrArg (fun v => (x, v)) (agree x (List.mem_append_right _ h))
  unfold predict Fit.learn
  rw [← same]
  exact congrArg (fun ans => Fit.fit L W ans (q*b) (2^(q*b))) eq

/-- Only the update of the cache sees f. All discovery and fitting
requests use a trial labeling computed entirely from the current cache. -/
def consult (oracle : Requests I) (data : Lists I) (W : Fin n → Input I) (s q b Δ : ℕ)
    (f : Input I → Bool) : DT I × List (Input I) :=
  execute (demand oracle data W q b Δ) (predict data W q b Δ) s f

theorem consult_congr {f g : Input I → Bool}
    (agree : ∀ x ∈ (consult oracle data W s q b Δ f).2, f x = g x) :
    consult oracle data W s q b Δ f = consult oracle data W s q b Δ g :=
  execute_congr agree

theorem consult_calls (oracle : Requests I) (data : Lists I) (W : Fin n → Input I)
    (s q b Δ : ℕ) (f : Input I → Bool) :
    (consult oracle data W s q b Δ f).2.length ≤ (Fintype.card I + 1) * s :=
  execute_cost _ _ _ _

theorem LocalReplay.consult_eq (r : LocalReplay oracle data) (t : DT I)
    (up : Monotone t.run) (size : t.leaves ≤ s) (W : Fin n → Input I) (q b Δ : ℕ) :
    (consult oracle data W s q b Δ t.run).1 = predict data W q b Δ t.run :=
  execute_correct (r.total W q b Δ) t up size

variable [DecidableEq J] [Fintype J] {H : Input J → Bool} {G : J → Input I → Bool}
    {B : J → Finset I} {ε : ℚ}

/-- The call bound now includes the requests for constructing all
observed lists. No earlier transcript is needed as input. -/
theorem consult_bound (r : LocalReplay oracle data) (pos : 0 < ε)
    (reg : Regular W (precision s ε)) (raw : DT I) (size : raw.leaves ≤ s)
    (uses : Uses B G) (force : Forces B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (comp : ∀ x, raw.run x = H (fun k => G k x)) (up : Monotone H)
    (gatesUp : ∀ j, Monotone (G j)) (t : DT J) (tree : t.run = H) (dep : depth t ≤ q)
    (lists : Catalogues (data raw.run) raw.run b (Δ*b) (recordRate Δ (threshold (q*b) ε))) :
    Accurate raw.run (q*b) s ε (consult oracle data W s q b Δ raw.run) := by
  have mono := composite_mono comp up gatesUp
  have bounded := train_bound pos reg raw size uses force width degree comp up gatesUp
    t tree dep lists []
  rw [Accurate, train, Fit.cached_eq mono] at bounded
  rw [Accurate, r.consult_eq raw mono size]
  exact ⟨bounded.1, bounded.2.1, bounded.2.2.1, bounded.2.2.2.1, consult_calls _ _ _ _ _ _ _ _⟩

end Direct.Section.Skip
