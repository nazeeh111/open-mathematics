import Direct.CutObserved
import Direct.CutConditional

/-! External checks on the fixed observation plan and its use on faces. -/

open Finset Direct.Cut Direct.Cut.Bucket
open scoped Classical
noncomputable section
namespace CheckBucket

variable {I J B L : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
  [Fintype J] [Nonempty J] [Fintype L] [Nonempty L]
  {base : J → Word B} {H : L → I → B} {R d l T : ℕ}
  {P S G : Finset I} {z : Word I}

theorem plan [Fintype B] (hd : d = 3*(R+l)) (ht : T = 32*d) (pd : 0 < d)
    (pairs : ∀ i j, i ≠ j →
      4*(profile T R+d)^2 * count {a | H a i = H a j} ≤ Fintype.card L)
    (bias : ParityBias base (32 * 2^d * 2^l * profile T R * (2*(profile T R)^2))
      (Fintype.card J))
    (t : Direct.Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ R)
    (data : {x // x ∈ requested H base} → Bool)
    (truth : ∀ x, data x = t.read x.val) :
    (requested H base).card ≤ Fintype.card L * Fintype.card J * (Fintype.card B + 1) ∧
    ∃ u : Direct.Budget.Tree I, train H base d l R T (unpack H base data) = some u ∧
      u.fresh ∧ u.rank ≤ R ∧ u.depth (fun _ => 1) ≤ d ∧
      2^l * err t.read u.read Set.univ ≤ 2 * space I :=
  fixed_list hd ht pd pairs bias t fr cap data truth

theorem order (hd : d = 3*(R+l)) (ht : T = 32*d) (pd : 0 < d)
    (pairs : CollisionBound H (profile T R+d))
    (bias : ParityBias base (resolution d l (profile T R)) (Fintype.card J))
    (t : Direct.Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ R)
    (size : P.card ≤ d) (sub : G ⊆ S)
    {g : ℕ} (gap : 2*(2*(profile T R)^2 * Fintype.card J * space I) < g)
    (sep : separates (fun C i => resolution d l (profile T R) * Fintype.card J *
      mass (C ∩ switched t.read i)) (box P z) S G g) :
    separates (edges H base (resolution d l (profile T R) * space I) t.read) (box P z) S G 1 := by
  obtain ⟨_,_,boxes⟩ := deterministic_faces hd ht pd pairs bias t fr cap
  exact boxes.prefix size sub gap sep

theorem terminal (hd : d = 3*(R+l)) (ht : T = 32*d) (pd : 0 < d)
    (pairs : CollisionBound H (profile T R+d))
    (bias : ParityBias base (resolution d l (profile T R)) (Fintype.card J))
    (t : Direct.Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ R)
    {u : Direct.Budget.Tree I} {j r w : ℕ}
    (depth : j = 3*(r+w)) (room : P.card + j ≤ d) (precision : w ≤ l)
    (free : Disjoint P S)
    (ret : search (decideLeaf
      (labels H base (resolution d l (profile T R)*space I) t.read)
      (fee (resolution d l (profile T R)*Fintype.card J) j w (mass (box P z))))
      j S (box P z) r = some u) :
    u.fresh ∧ u.only (· ∈ S) ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ j ∧
    2^w * err t.read u.read (box P z) ≤ 2 * mass (box P z) := by
  obtain ⟨pk,den,boxes⟩ := deterministic_faces hd ht pd pairs bias t fr cap
  exact boxes.terminal pk den depth room precision free ret

end CheckBucket

#print axioms CheckBucket.plan
#print axioms CheckBucket.order
#print axioms CheckBucket.terminal
