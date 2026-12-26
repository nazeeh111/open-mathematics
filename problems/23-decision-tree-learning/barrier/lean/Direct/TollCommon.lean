import Direct.TollBridge

/-! The common section on two crossing nontrivial modules factors through AND or OR. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {X Y Z : Type} {m : X → Y → Bool} {n : X → Z → Bool}
    {P : Z → Bool → Bool} {Q : Y → Bool → Bool} {u : X → Bool}

def depends (m : X → Y → Bool) := ∃ x y v, m x y ≠ m x v

theorem Link.turn (h : Link m n P Q u) : Link n m Q P u :=
  ⟨h.onto,h.nrow,h.mrow,fun z y a => (h.commute y z a).symm⟩

theorem Link.has_stop (h : Link m n P Q u) (d : Corners m n P Q) (v : depends m) :
    ∃ y b, unchanging (Q y) b := by
  by_contra no
  have any (y : Y) : identityMap (Q y) :=
    forces_id (d.right y) (fun b all => no ⟨y,b,all⟩)
  obtain ⟨x,y,r,p⟩ := v
  apply p
  rw [h.mrow,h.mrow,any y _,any r _]

theorem Link.agree (h : Link m n P Q u) (y : Y) (z : Z)
    {a b : Bool} (p : unchanging (P z) a) (q : unchanging (Q y) b) : a = b :=
  (p _).symm.trans ((h.commute y z false).trans (q _))

def combine (b r t : Bool) := if b then (r || t) else (r && t)

theorem step_op {r : Bool → Bool} {b : Bool} (ok : rising r)
    (h : ∀ a, unchanging r a → a = b) (t : Bool) :
    r t = combine b t (r (!b)) := by
  rcases unary ok with e|⟨a,e⟩
  · rw [e _,e _]
    cases b <;> cases t <;> rfl
  have eq := h a e
  rw [e _,e _,eq]
  cases b <;> cases t <;> rfl

theorem Corners.common (d : Corners m n P Q)
    (left : ∃ y, varied (fun x => m x y)) (right : ∃ z, varied (fun x => n x z))
    (e : depends m) (r : depends n) :
    ∃ b u, varied u ∧
      (∀ x y, m x y = combine b (u x) (Q y (!b))) ∧
      (∀ x z, n x z = combine b (u x) (P z (!b))) ∧
      (∀ x y z, P z (m x y) = combine b (m x y) (P z (!b))) := by
  obtain ⟨u,h⟩ := d.bridge left right
  obtain ⟨y,a,aa⟩ := h.has_stop d e
  obtain ⟨z,b,bb⟩ := h.turn.has_stop d.turn r
  have eq := h.agree y z bb aa
  subst a
  have p (v : Z) : ∀ c, unchanging (P v) c → c = b := fun _ q => h.agree y v q aa
  have q (w : Y) : ∀ c, unchanging (Q w) c → c = b :=
    fun _ s => (h.agree w z bb s).symm
  exact ⟨b,u,h.onto,
    fun x w => (h.mrow x w).trans (step_op (d.right w) (q w) _),
    fun x v => (h.nrow x v).trans (step_op (d.left v) (p v) _),
    fun _ _ v => step_op (d.left v) (p v) _⟩

end Direct.Toll
