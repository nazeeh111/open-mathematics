import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import OrbitPairParity

namespace PlaneReduction

/-- Scalar maps used to write the square in the eight-element component. -/
def four (x : ZMod 2) : ZMod 8 := 4 * (x.val : ZMod 8)
def low (x : ZMod 8) : ZMod 4 := x.val
def twice (x : ZMod 4) : ZMod 8 := 2 * (x.val : ZMod 8)
def pairCost (b : ZMod 2) : ZMod 4 := 2 * (b.val : ZMod 4)

private theorem four_add : ∀ a b, four (a+b) = four a + four b := by decide
private theorem low_mul_rule : ∀ x y b, low (x+y+four b) = low x + low y := by decide
private theorem low_inv_rule : ∀ x b, low (-x-four b) = -low x := by decide
private theorem double_rule : ∀ z b, z+z+four b = twice (low z + pairCost b) := by decide
private theorem four_zero : four 0 = 0 := by decide

variable {J : Type*}
abbrev Bits (J : Type*) := J → ZMod 2

/-- The edge-label group with the specified binary bilinear form. -/
@[ext] structure Label (L : Bits J →+ Bits J →+ ZMod 2) where
  bits : Bits J
  scalar : ZMod 8

variable {L : Bits J →+ Bits J →+ ZMod 2}

instance : Group (Label L) where
  mul x y := ⟨x.bits+y.bits, x.scalar+y.scalar+four (L x.bits y.bits)⟩
  one := ⟨0,0⟩
  inv x := ⟨-x.bits,-x.scalar-four (L (-x.bits) x.bits)⟩
  mul_assoc x y z := by
    apply Label.ext
    · exact add_assoc _ _ _
    · change x.scalar+y.scalar+four (L x.bits y.bits)+z.scalar+four (L (x.bits+y.bits) z.bits) =
        x.scalar+(y.scalar+z.scalar+four (L y.bits z.bits))+four (L x.bits (y.bits+z.bits))
      simp only [map_add,AddMonoidHom.add_apply,four_add]
      abel
  one_mul x := by
    apply Label.ext
    · exact zero_add _
    · change 0+x.scalar+four (L 0 x.bits) = x.scalar
      simp [four_zero]
  mul_one x := by
    apply Label.ext
    · exact add_zero _
    · change x.scalar+0+four (L x.bits 0) = x.scalar
      simp [four_zero]
  inv_mul_cancel x := by
    apply Label.ext
    · exact neg_add_cancel _
    · change -x.scalar-four (L (-x.bits) x.bits)+x.scalar+four (L (-x.bits) x.bits) = 0
      abel

/-- Elements supported only on the scalar coordinate are central. -/
theorem central_scalar (z : ZMod 8) (x : Label L) : Commute (⟨0,z⟩ : Label L) x := by
  apply Label.ext
  · change 0+x.bits=x.bits+0
    simp
  · change z+x.scalar+four (L 0 x.bits) = x.scalar+z+four (L x.bits 0)
    simp [four_zero,add_comm]

theorem scalar_pow (z : ZMod 8) (n : ℕ) :
    (⟨0,z⟩ : Label L)^n = ⟨0,n • z⟩ := by
  induction n with
  | zero => change (⟨0,0⟩ : Label L) = ⟨0,0 • z⟩; simp
  | succ n ih =>
    rw [pow_succ,ih]
    apply Label.ext
    · change (0 : Bits J)+0=0
      simp
    · change n • z + z + four (L 0 0) = (n+1) • z
      simp [four_zero, add_nsmul, add_mul]

theorem inverse_low (x : Label L) : low x⁻¹.scalar = -low x.scalar :=
  low_inv_rule _ _

theorem path_coordinates (path : List (Label L)) :
    path.prod.bits = (path.map Label.bits).sum ∧
    low path.prod.scalar = (path.map (fun x => low x.scalar)).sum := by
  induction path with
  | nil => constructor <;> rfl
  | cons x path ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    constructor
    · change x.bits + path.prod.bits = _
      rw [ih.1]
    · change low (x.scalar+path.prod.scalar+four (L x.bits path.prod.bits)) = _
      rw [low_mul_rule,ih.2]

/-- In particular this covers signed paths: reverse edge labels are
group inverses and their scalar residues are negatives by inverse_low. -/
theorem path_square (path : List (Label L)) :
    path.prod^2 = ⟨0, twice ((path.map (fun x => low x.scalar)).sum +
      pairCost (L (path.map Label.bits).sum (path.map Label.bits).sum))⟩ := by
  obtain ⟨hb,hs⟩ := path_coordinates path
  rw [pow_two]
  apply Label.ext
  · funext i
    change path.prod.bits i + path.prod.bits i = 0
    exact (by decide : ∀ x : ZMod 2, x+x=0) _
  · change path.prod.scalar+path.prod.scalar+four (L path.prod.bits path.prod.bits) = _
    rw [double_rule, hb, hs]

theorem label_eighth_power (x : Label L) : x^8 = 1 := by
  have sq : x^2 = ⟨0,twice (low x.scalar + pairCost (L x.bits x.bits))⟩ := by
    simpa using path_square [x]
  rw [show (8 : ℕ) = 2*4 by decide, pow_mul, sq, scalar_pow]
  change (⟨0,4 • twice (low x.scalar + pairCost (L x.bits x.bits))⟩ : Label L) = ⟨0,0⟩
  rw [(by decide : ∀ b : ZMod 4, (4 : ℕ) • twice b = 0)]

/-- Two cosets exchanged by the square translation contribute equal bits
and cancel, even when several such pairs occur. -/
theorem swapped_plane_sum {κ : Type*} (s : Finset κ) (left right : κ → ZMod 2)
    (same : ∀ i ∈ s, left i = right i) :
    (∑ i ∈ s, (pairCost (left i) + pairCost (right i))) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [same i hi]
  exact (by decide : ∀ b : ZMod 2, pairCost b + pairCost b = 0) _

/-- The diagonal of the bilinear form on one orbit counts unordered
supported pairs. Each actual two-element subset is given either orientation. -/
theorem diagonal_pair_count [DecidableEq J] (O : Finset J) (a : Bits J)
    (first second : Finset J → J)
    (orientation : ∀ q ∈ O.powersetCard 2, q = {first q,second q}) :
    (∑ q ∈ O.powersetCard 2, a (first q) * a (second q)) =
      ((O.filter (fun e => a e = 1)).card.choose 2 : ZMod 2) := by
  classical
  let S := O.filter (fun e => a e = 1)
  have inside : S ⊆ O := Finset.filter_subset _ _
  have term_value (q) (hq : q ∈ O.powersetCard 2) :
      a (first q) * a (second q) = if q ∈ S.powersetCard 2 then 1 else 0 := by
    have hsub := (Finset.mem_powersetCard.mp hq).1
    have elems : first q ∈ O ∧ second q ∈ O := by
      constructor <;> apply hsub <;> conv => lhs; rw [orientation q hq]
      all_goals simp
    have equiv : q ∈ S.powersetCard 2 ↔ a (first q)=1 ∧ a (second q)=1 := by
      rw [Finset.mem_powersetCard, (Finset.mem_powersetCard.mp hq).2, eq_self, and_true]
      conv => lhs; lhs; rw [orientation q hq]
      simp [S, Finset.insert_subset_iff, elems]
    simp only [equiv]
    exact (by decide : ∀ x y : ZMod 2, x*y = if x=1 ∧ y=1 then 1 else 0) _ _
  calc
    _ = ∑ q ∈ O.powersetCard 2, (if q ∈ S.powersetCard 2 then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl term_value
    _ = _ := by
      rw [← Finset.sum_filter]
      have h : (O.powersetCard 2).filter (· ∈ S.powersetCard 2) = S.powersetCard 2 := by
        ext q
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨Finset.powersetCard_mono inside h,h⟩⟩
      rw [h, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

private theorem doubled_pair_count (k : ℕ) :
    (2 : ZMod 4) * ((2*k).choose 2 : ZMod 4) = 2*(k : ZMod 4) := by
  change ((2 : ℕ) : ZMod 4) * _ = ((2 : ℕ) : ZMod 4) * _
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff' _ _ 4).mpr
  have h := OrbitPairParity.pair_count k
  omega

/-- A plane containing t splits into pairs. Each pair has equal signed
edge coefficients and therefore contributes one input integer here. The
binomial contribution equals the total signed weight of the whole orbit
modulo four. This includes negative coefficients of reverse edges. -/
theorem fixed_plane_sum {κ : Type*} (s : Finset κ) (w : κ → ℤ) :
    let k := (s.filter (fun i => ((w i : ZMod 4).val % 2) = 1)).card
    (2 : ZMod 4) * ((2*k).choose 2 : ZMod 4) =
      ∑ i ∈ s, ((w i : ZMod 4) + (w i : ZMod 4)) := by
  dsimp only
  rw [doubled_pair_count]
  symm
  calc
    _ = ∑ i ∈ s, (if (w i : ZMod 4).val % 2 = 1 then (2 : ZMod 4) else 0) :=
      Finset.sum_congr rfl (fun i _ =>
        (by decide : ∀ z : ZMod 4, z+z = if z.val % 2 = 1 then 2 else 0) _)
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

section Paths
variable {G A : Type*} [Group G] [AddCommGroup A]

/-- The G-component gives the step in the quotient; the additive component
is its signed edge chain based at 1. A spoke difference can be one step. -/
def chainFrom (act : G →* AddMonoid.End A) (g : G) : List (G × A) → A
  | [] => 0
  | (q,e)::w => act g e + chainFrom act (g*q) w

private theorem chain_translate (act : G →* AddMonoid.End A) (g h : G) (w : List (G × A)) :
    chainFrom act (g*h) w = act g (chainFrom act h w) := by
  induction w generalizing h with
  | nil => simp [chainFrom]
  | cons a w ih =>
    rcases a with ⟨q,e⟩
    simp only [chainFrom, map_add, mul_assoc, ih, map_mul]
    rfl

private theorem chain_append (act : G →* AddMonoid.End A) (g : G) (u v : List (G × A)) :
    chainFrom act g (u++v) = chainFrom act g u + chainFrom act (g * (u.map Prod.fst).prod) v := by
  induction u generalizing g with
  | nil => simp [chainFrom]
  | cons a u ih =>
    rcases a with ⟨q,e⟩
    simp [chainFrom, ih, mul_assoc, add_assoc]

/-- The fourth-power path chain from 1 is the sum of the chain of one
traversal and its left translates by q, q², q³. -/
theorem fourth_chain (act : G →* AddMonoid.End A) (w : List (G × A)) :
    let q := (w.map Prod.fst).prod
    let C := chainFrom act 1 w
    chainFrom act 1 (w++(w++(w++w))) = C + act q C + act (q^2) C + act (q^3) C := by
  dsimp only
  have tr (q : G) : chainFrom act q w = act q (chainFrom act 1 w) := by
    simpa using chain_translate act q 1 w
  simp only [chain_append,one_mul]
  rw [← pow_two, ← pow_succ]
  let q := (w.map Prod.fst).prod
  rw [tr q, tr (q^2), tr (q^3)]
  simp only [q, add_assoc]

end Paths

/-- A word on a signed alphabet follows its steps, adding their costs at
the successive vertices. -/
def walkCost {B S : Type*} (step : B → S → B) (cost : B → S → ZMod 4) :
    B → List S → B × ZMod 4
  | g, [] => (g,0)
  | g, s::w =>
    let next := walkCost step cost (step g s) w
    (next.1, cost g s + next.2)

theorem potential_integral {B S : Type*} (step : B → S → B) (cost : B → S → ZMod 4)
    (p : B → ZMod 4) (gradient : ∀ g s, cost g s = p (step g s) - p g)
    (g : B) (w : List S) :
    (walkCost step cost g w).2 = p (walkCost step cost g w).1 - p g := by
  induction w generalizing g with
  | nil => simp [walkCost]
  | cons s w ih =>
    simp only [walkCost, gradient, ih]
    abel

/-- Transport from the checked fiber to its image under any fiber bijection.
Mathlib composes permutations as functions, so transport back to the source
is written v⁻¹*(w^8)*v. -/
theorem fixes_image_fiber {B : Type*} (v w : Equiv.Perm B) (F : Set B)
    (fixed : ∀ z ∈ F, (v⁻¹ * w^8 * v) z = z) : ∀ z ∈ v '' F, (w^8) z = z := by
  rintro _ ⟨z,hz,rfl⟩
  have h := congrArg v (fixed z hz)
  simpa [Equiv.Perm.mul_apply] using h

#print axioms diagonal_pair_count
#print axioms label_eighth_power
#print axioms fixes_image_fiber
#print axioms potential_integral
#print axioms fixed_plane_sum
#print axioms fourth_chain
#print axioms path_square
#print axioms swapped_plane_sum
end PlaneReduction
