import Direct.DepthBuckets
import Direct.FlowCone

/-! Every certificate compatible with the first child is counted in at
least one group. The second subtree may use any of the same variables. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

open Direct.Primes.Flow (demand)
variable {I J : Type} [DecidableEq I] {T S : Finset I} {f : Fn I}
  {b c : Bool} {i : I} {y : Input I} {d : ℕ} {w : Bool → ℝ} {M C : ℝ}
  {A : Finset J} {P : J → Finset I} {x : J → Input I}

theorem unpinned (pos : ∀ b, 0 ≤ w b) (v : Signed A P x f b)
    (h : together A P x i c T y) (left : tagged (step f i c) b T y)
    (skip : ∀ j ∈ A, i ∉ P j)
    (right : Below w (pin T y (step f i (!c))) b M) :
    mass w A P x ≤ M*cost w T y := by
  have s : Signed A (fun j => P j \ T) x (pin T y (step f i (!c))) b := by
    refine ⟨v.1.without h.inc,?_⟩
    intro j hj
    exact remainder (v.2 _ hj) (skip j hj) (from_left left (h _ hj).2.2)
      (h.inc _ hj).1 (h _ hj).2.2
  rw [mass_factor w h.inc]
  exact mul_le_mul_of_nonneg_right (right s) (cost_nn pos T y)

theorem price_group (pos : ∀ b, 0 ≤ w b) (v : Signed A P x f b)
    (h : together A P x i c T y) (left : tagged (step f i c) b T y)
    (ih : BoundAt I d w M) (sub : Realized d (step f i (!c)))
    (one : 1 ≤ C) (more : Avoid (step f i (!c)) b → w c+M ≤ C) :
    mass w A P x ≤ C * cost w T y := by
  by_cases used : Avoid (pin T y (step f i (!c))) b
  case neg =>
    exact (free_right pos v h left used).trans (le_mul_of_one_le_left
      (cost_nn pos _ _) one)
  have avoids : Avoid (step f i (!c)) b := by
    obtain ⟨z,no⟩ := used
    exact ⟨fixBits T y z,no⟩
  have bound : Below w (pin T y (step f i (!c))) b M := by
    intro K E R w valid
    exact ih (sub.restrict T y) used valid
  rw [mass_split w A P x (fun j => i ∈ P j)]
  have pin := forced_root pos (v.sub (portion_sub A (fun j => i ∈ P j)))
    (h.sub (portion_sub _ _)) left (fun _ hj => (in_portion.mp hj).2)
  have skip := unpinned pos (v.sub (portion_sub A (fun j => i ∉ P j)))
    (h.sub (portion_sub _ _)) left (fun _ hj => (in_portion.mp hj).2) bound
  apply le_trans (add_le_add pin skip)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (more avoids) (cost_nn pos T y)

variable [Fintype I]

def allPrimes (f : Fn I) (b : Bool) :=
  (univ : Finset (Pattern I)).filter fun p => p.2 = trim p.1 p.2 ∧ tagged f b p.1 p.2

theorem all_valid (f : Fn I) (b : Bool) :
    Signed (allPrimes f b) Prod.fst Prod.snd f b := by
  refine ⟨?_,fun _ h => (mem_filter.mp h).2.2⟩
  intro p hp r hr same agree
  have l := canonical p r.2 (mem_filter.mp hp).2.1 (fun i hi => (agree i hi).symm)
  have u := canonical r r.2 (mem_filter.mp hr).2.1 (fun _ _ => rfl)
  change p.1 = r.1 at same
  rw [same] at l
  exact l.trans u.symm

theorem partial_cover (pos : ∀ b, 0 ≤ w b) (v : Signed A P x f b)
    (ok : ∀ j ∈ A, i ∈ P j → x j i = c)
    (ih : BoundAt I d w M) (sub : ∀ u, Realized d (step f i u))
    (first : Avoid (step f i c) b) (one : 1 ≤ C)
    (more : Avoid (step f i (!c)) b → w c+M ≤ C) :
    mass w A P x ≤ C*M := by
  let L := step f i c
  let Q := allPrimes L b
  let hit := fun (p : Pattern I) (j : J) => bucket (P j) (x j) i c p.1 p.2
  have cover : ∀ j ∈ A, ∃ p ∈ Q, hit p j := by
    intro j hj
    obtain ⟨U,u,t⟩ := subprime (drop_root (v.2 _ hj) (ok _ hj))
    have same := agree_trim U (x j)
    refine ⟨record U (x j),mem_filter.mpr ⟨mem_univ _,Direct.Primes.Flow.canonical_record U (x j),
      t.1.transfer same,t.demands _ same⟩,ok _ hj,u,fun l h => (same _ h).symm⟩
  refine le_trans (mass_cover (P := P) (x := x) pos Q hit cover) ?_
  have firstBound : mass w Q Prod.fst Prod.snd ≤ M := ih (sub c) first (all_valid L b)
  apply le_trans _ (mul_le_mul_of_nonneg_left firstBound (zero_le_one.trans one))
  unfold mass
  rw [mul_sum]
  refine sum_le_sum ?_
  intro p hp
  have h : together (portion A (hit p)) P x i c p.1 p.2 :=
    fun _ hj => (in_portion.mp hj).2
  exact price_group pos (v.sub (portion_sub _ _)) h (mem_filter.mp hp).2.2
    ih (sub _) one more

end Direct.Primes.Depth
