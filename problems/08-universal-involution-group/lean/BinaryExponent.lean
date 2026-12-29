import FiniteCollection
import CentralGeneration

/-!
The same collection argument gives an explicit kind of exponent bound.
A word in involutions in the nth upper central term is killed by 2^n.
This works inside subgroups of an admissible group without any appeal
to a finite-group classification theorem.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

def iterateSquare : Nat → A → A
  | 0, x => x
  | n+1, x => iterateSquare n (square G.mul x)

theorem positive_inv {S : List A} (sq : ∀ s ∈ S, square G.mul s = G.one)
    {x : A} (h : G.Positive S x) : G.Positive S (G.inv x) := by
  induction h with
  | one =>
    rw [G.inv_one]
    exact .one
  | @snoc y z _ hz ih =>
    rw [G.inv_mul, G.inverse_unique (x := z) (y := z) (sq _ hz)]
    exact G.positive_mul (G.positive_mem hz) ih

theorem square_extension (x t : A) (h : square G.mul t = G.one) :
    square G.mul (x*t) = square G.mul x * G.conj (G.comm t x) t := by
  have e : t*t = G.one := h
  calc
    _ = x * ((t*x) * t) := by simp only [square, G.assoc]
    _ = x * (((x*t) * G.comm t x) * t) := by rw [← G.interchange t x]
    _ = _ := by
      unfold conj square
      rw [G.inverse_unique e]
      simp only [G.assoc]

theorem square_tail {S T : List A} (sq : ∀ s ∈ S, square G.mul s = G.one)
    (st : ∀ t ∈ T, square G.mul t = G.one)
    (normal : ∀ t ∈ T, ∀ s ∈ S, G.Positive T (G.comm t s))
    (basic : ∀ x ∈ S, ∀ y ∈ S, G.Positive T (G.comm x y))
    {x : A} (hx : G.Positive S x) : G.Positive T (square G.mul x) := by
  induction hx with
  | one =>
    rw [square, G.oneMul]
    exact .one
  | @snoc y z hy hz ih =>
    rw [G.square_extension _ _ (sq _ hz), G.comm_flip]
    exact G.positive_mul ih (G.positive_conj normal
      (G.positive_inv st (G.positive_comm normal basic hy hz)) hz)

theorem tails_normal {S : List A} {n : Nat} (ht : ∀ s ∈ S, G.UpperTerm (n+1) s) :
    ∀ t ∈ G.tails S n, ∀ s ∈ S, G.Positive (G.tails S n) (G.comm t s) := by
  intro t h s hs
  obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,hv⟩ := List.mem_flatMap.mp he
  rcases G.descendant_step (ht x hx y) hv hs with e | e
  · rw [e]
    exact .one
  · exact G.positive_mem (List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,e⟩⟩)

theorem tails_basic (S : List A) (n : Nat) :
    ∀ x ∈ S, ∀ y ∈ S, G.Positive (G.tails S n) (G.comm x y) :=
  fun x hx y hy => G.positive_mem (List.mem_flatMap.mpr ⟨x,hx,
    List.mem_flatMap.mpr ⟨y,hy,G.descendant_root _ _ _⟩⟩)

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.Model

variable (M : Model k A)

theorem positive_exponent (n : Nat) (S : List A) (sq : ∀ s ∈ S, square M.mul s = M.one)
    (ht : ∀ s ∈ S, M.groupLaws.UpperTerm n s) {x : A} (hx : M.groupLaws.Positive S x) :
    M.groupLaws.iterateSquare n x = M.one := by
  induction n generalizing S x with
  | zero =>
    change x = M.groupLaws.one
    induction hx with
    | one => rfl
    | @snoc y z _ hz ih =>
      rw [show z = M.groupLaws.one from ht z hz, M.groupLaws.mulOne, ih]
  | succ n ih =>
    let G := M.groupLaws
    have lower (t : A) (h : t ∈ G.tails S n) : G.UpperTerm n t ∧ square G.mul t = G.one := by
      obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp h
      obtain ⟨v, hv, hl⟩ := List.mem_flatMap.mp he
      exact M.descendant_bounds sq (ht u hu v) (M.comm_square_mem (sq _ hu) (sq _ hv)) hl
    rw [GroupLaws.iterateSquare]
    exact ih _ (fun t h => (lower t h).2) (fun t h => (lower t h).1)
      (G.square_tail sq (fun t h => (lower t h).2) (G.tails_normal ht) (G.tails_basic S n) hx)

end UniversalInvolutionGroup.Model

namespace UniversalInvolutionGroup.ColourDescent

theorem exponent_at_height {n : Nat} (h : ∀ x : G4, U.UpperTerm n x) (x : G4) :
    U.iterateSquare n x = one := by
  let S : List G4 := ([0,1,2,3] : List Mark).map gen
  have sq (s : G4) (hs : s ∈ S) : square mul s = one := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    exact (canonical 4).genSq i
  apply (canonical 4).positive_exponent n S sq (fun t _ => h t)
  refine induction_on_marks (U.Positive S) .one ?_ x
  intro y i hy
  exact .snoc hy (List.mem_map.mpr ⟨i, (by decide : ∀ j : Mark, j ∈ [0,1,2,3]) i, rfl⟩)

end UniversalInvolutionGroup.ColourDescent
