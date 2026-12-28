import Direct.TwinStack
import Direct.TwinHidden
import Direct.TwinGraph
import Direct.TwinMiss
import Direct.TwinRemainder
import Direct.TwinOutput

/-! Independent statements checking the interface of the two continuations. -/

open Finset Direct.Pilot Direct.Relay Direct.Twin
open scoped Classical
noncomputable section
namespace CheckTwin

variable {I : Type}

theorem hidden {l u : Square} (a : l.increasing) (b : u.increasing)
    (le : l.below u) (diff : l ≠ u) (bot : l.ll = u.ll) (top : l.hh = u.hh) :
    l.ll = false ∧ u.ll = false ∧ l.hh = true ∧ u.hh = true ∧
    ((l.hl = false ∧ u.hl = true) ∨ (l.lh = false ∧ u.lh = true)) :=
  Square.dormant a b le diff bot top

theorem support {l u : Direct.Twin.Section I} (ordered : l.ordered u)
    (agree : ∀ b, l.signal b = u.signal b) (active : ∃ b, l.signal b ≠ 0) :
    l.key = u.key :=
  Direct.Twin.Section.same_key ordered agree active

theorem surviving {E : I → I → Prop} {i j : I} (edge : E i j)
    (excluded : ∀ b, word E b i = true → word E b j = false → False) :
    conflict E i ∧ conflict E j :=
  after_words edge excluded

section
variable [DecidableEq I] {t : Test I} {S D G J U : Finset I}
  {x y K C : I → Bool} {V d m : ℝ} {w : I → ℝ} {j : I}

theorem force (nonzero : face S.toList (label t) x ≠ 0) :
    ∃ z, (∀ a, a ∉ S → x a = z a) ∧ S ⊆ t.seen z :=
  forcing_path nonzero

theorem extend (skip : Disjoint S (t.front K x))
    (nonzero : face S.toList (label t) x ≠ 0) :
    ∃ z, (∀ i ∈ t.front K x, x i = z i) ∧ t.front K x ∪ S ⊆ t.seen z ∧
      t.paid C K x ≤ t.toll C z :=
  extend_face C skip nonzero

theorem last (ref : Capacity t C w V) (openStep : t.query K x ≠ none)
    (ok : ∀ i ∈ t.front K x, x i = y i)
    (past : D ⊆ t.seen y) (seen : j ∈ t.seen y) (out : j ∉ D)
    (high : V-d ≤ w j) (cost : m ≤ (t.paid C K x : ℝ)+1) :
    (∑ i ∈ D, w i) ≤ d ∧ m + (∑ i ∈ D, w i) ≤ 1+d :=
  last_step ref openStep ok past seen out high cost

theorem retained (ref : Capacity t C w V) (before : D ⊆ t.front K x)
    (ok : ∀ i ∈ t.front K x, x i = y i)
    (later : S ⊆ t.seen y) (sep : Disjoint D S) :
    (∑ i ∈ S, w i) ≤ V - (∑ i ∈ D, w i) ∧
    (t.toll C y : ℝ) + (∑ i ∈ S, w i) ≤ V - (∑ i ∈ D, w i) + 1 :=
  residual_capacity ref before ok later sep

theorem unbought (ref : Capacity t C w V)
    (p : pressure t G (t.front K x)) (big : ∀ g ∈ G, V - d ≤ w g)
    (cost : ∀ a ∈ J, d < w a) (out : Disjoint J G) (relevant : J.Nonempty)
    (inside : j ∈ U) (miss : j ∉ D) (actual : ∀ a ∈ U, a ∈ t.front K x → a ∈ D)
    (past : D ⊆ t.front K x) (hit : face (insert j J).toList (label t) x ≠ 0) :
    (t.paid C K x : ℝ) + (∑ i ∈ D, w i) + (∑ i ∈ insert j J, w i) ≤ 1+V ∧
      ∀ g ∈ G, t.query K x ≠ some g :=
  third_free ref p big cost out relevant inside miss actual past hit

theorem corners {f : (I → Bool) → Bool} (mono : Monotone f) :
    (∀ y, f (corner t y) = t.run y) ↔ (∀ y, t.run y = f y) :=
  exact_by_corners mono

theorem fair [Fintype I] {f : (I → Bool) → Bool} {fee k : ℕ}
    (fr : Direct.Twin.fresh t) (up : Monotone f)
    (score : ∀ y, errors t y ≤ fee)
    (early : ∀ y, Direct.Twin.length t y < 3*(fee+k) → f (corner t y) = t.run y) :
    2^k * (mistakes t f).card ≤ Fintype.card (I → Bool) :=
  Direct.Twin.uniform fr up score early
end

section
variable {V H P q x p z w d M A B : ℝ}

theorem both (tiny : 1+d ≤ M/50000) (outside : B ≤ V-M)
    (budget : V-d ≤ H) (scale : 64*q ≤ M) (hit : H-4*q ≤ A+B) (pos : 0 ≤ q) :
    d < A :=
  pair_expensive tiny outside budget scale hit pos

theorem first_margin (lost : w+H ≤ V+z) (s : 16*z ≤ q)
    (unit : 1 ≤ z) (failed : p < H-q/2) :
    3*q/8 + (w-x) < V-x-p :=
  residual lost s unit failed

theorem outside (cut : z = 1+d-w) (gap : 3*q/8 + (w-x) < V-x-p)
    (s : 16*z ≤ q) (unit : 1 ≤ z) (bought : x ≤ w) (bill : P ≤ x+p) :
    1+d-x + q + z ≤ 4*(V-P) :=
  funded cut gap s unit bought bill

theorem inside (gap : 3*q/8 + (w-x) < V-x-p) (s : 16*z ≤ q)
    (unit : 1 ≤ z) (bill : P ≤ w+p) :
    q+z ≤ 3*(V-P) :=
  extra_inside gap s unit bill

theorem simple (tiny : 1+d ≤ M/50000) (scale : 64*q ≤ M)
    (pos : 0 ≤ q) (bill : P ≤ d+4*q+(V-M)) :
    P ≤ V-M/2 :=
  projection tiny scale pos bill
end
end CheckTwin

#print axioms CheckTwin.hidden
#print axioms CheckTwin.support
#print axioms CheckTwin.surviving
#print axioms CheckTwin.force
#print axioms CheckTwin.extend
#print axioms CheckTwin.last
#print axioms CheckTwin.retained
#print axioms CheckTwin.unbought
#print axioms CheckTwin.corners
#print axioms CheckTwin.fair
#print axioms CheckTwin.both
#print axioms CheckTwin.first_margin
#print axioms CheckTwin.outside
#print axioms CheckTwin.inside
#print axioms CheckTwin.simple
