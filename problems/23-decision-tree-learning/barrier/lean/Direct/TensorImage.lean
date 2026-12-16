import Direct.Axis
import Direct.CodeShape

/-! Interpolation from separate witnesses on each axis-parallel line.
Each witness can be a different message. -/

open Finset Direct.Coding Direct.Coding.Grid
open scoped BigOperators Classical
noncomputable section
namespace Direct.Tensor
variable {F : Type} [Field F] {r b d m N a : ℕ}
  (node : Fin r ↪ F) (e : F ≃+ Word b)

theorem interpolate (Y : (Fin d → F) → Word b) (x : Cells r d → Word b)
    (correct : ∀ g, encode node e x (base node g) = Y (base node g))
    (lines : ∀ p : Fin d → F, ∀ j : Fin d, ∃ y : Cells r d → Word b,
      ∀ t : F, encode node e y (Function.update p j t) = Y (Function.update p j t)) :
    ∀ p, encode node e x p = Y p := by
  have step : ∀ S : Finset (Fin d), ∀ p : Fin d → F,
      (∀ j ∉ S, ∃ u, p j = node u) → encode node e x p = Y p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro p hp
      choose g ok using fun j => hp j (by simp)
      have eq : p = base node g := funext ok
      rw [eq]
      exact correct _
    | @insert j S _ ih =>
      intro p hp
      obtain ⟨y,hy⟩ := lines p j
      have agree : ∀ u, value node e x (Function.update p j (node u)) =
          value node e y (Function.update p j (node u)) := by
        intro u
        apply e.injective
        refine Eq.trans (ih _ ?_) (hy _).symm
        intro i hi
        by_cases h : i = j
        · subst i; exact ⟨u,Function.update_self _ _ _⟩
        rw [Function.update_of_ne h]
        exact hp _ (fun hh => hi ((mem_insert.mp hh).resolve_left h))
      have same : value node e x p = value node e y p := by
        rw [axis node e x p j,axis node e y p j]
        exact sum_congr rfl fun u _ => congrArg (fun t => t * _) (agree u)
      have atP := hy (p j)
      rw [Function.update_eq_self] at atP
      exact (congrArg e same).trans atP
  exact fun p => step univ p (fun i hi => False.elim (hi (mem_univ i)))

theorem combine_data (idx : Fin m ↪ Cells r d × Fin b)
    (msg : (Fin d → F) → Word m) :
    ∃ x : Word m, ∀ g, encode node e (pad idx x) (base node g) =
      encode node e (pad idx (msg (base node g))) (base node g) := by
  let x := fun j => msg (base node (idx j).1) j
  refine ⟨x,?_⟩
  intro g
  simp only [encode,at_node]
  suffices same : pad idx x g = pad idx (msg (base node g)) g by rw [same]
  funext j
  unfold pad
  split
  next h =>
    unfold x
    rw [h.choose_spec]
  rfl

theorem inner_unique (M : Fin (16*a) → Word b)
    (positive : 0 < a)
    (dist : ∀ v, v ≠ 0 → 2*a ≤ (univ.filter fun i => dot (M i) v ≠ 0).card)
    {x y : Word b} (equal : ∀ i, dot (M i) x = dot (M i) y) : x = y := by
  have plus : ∀ t : Bit, t+t=0 := by decide
  have zero : x+y = 0 := by
    by_contra nz
    have h := dist _ nz
    have val : ∀ i, dot (M i) (x+y) = 0 := fun i => by
      rw [dot_add,equal,plus]
    simp [val] at h
    omega
  have same : y+y = 0 := funext fun _ => plus _
  exact add_right_cancel (zero.trans same.symm)

variable [Fintype F] (idx : Fin m ↪ Cells r d × Fin b)
  (M : Fin (16*a) → Word b) (pos : 0 < a)
  (dist : ∀ v, v ≠ 0 → 2*a ≤ (univ.filter fun i => dot (M i) v ≠ 0).card)
  (fin : ((Fin d → F) × Fin (16*a)) ≃ Fin N)
  (room : 2*(d*r+1) ≤ Fintype.card F)

def code : Parity.Hom m N :=
  Parity.ofBits (concatenate idx (Grid.outer node e room) M fin)
    (concatenate_add idx (Grid.outer node e room) M fin)

theorem code_bit (x : Word m) (p : Fin d → F) (i : Fin (16*a)) :
    code node e idx M fin room x (fin (p,i)) =
      dot (M i) (encode node e (pad idx x) p) := by
  change concatenate idx (Grid.outer node e room) M fin x (fin (p,i)) = _
  rw [concatenate,fin.symm_apply_apply]
  rfl

include pos dist in
theorem closed (z : Word N)
    (valid : ∀ S : Finset (Fin N), S.card ≤ Fintype.card F*(16*a) →
      Parity.Possible (code node e idx M fin room) z S) :
    z ∈ LinearMap.range (code node e idx M fin room) := by
  have witness : ∀ A : Finset (Fin d → F), A.card ≤ Fintype.card F →
      ∃ x : Word m, ∀ p ∈ A, ∀ i : Fin (16*a),
        dot (M i) (encode node e (pad idx x) p) = z (fin (p,i)) := by
    intro A size
    let S := (A ×ˢ (univ : Finset (Fin (16*a)))).map fin.toEmbedding
    have small : S.card ≤ Fintype.card F*(16*a) := by
      unfold S
      rw [card_map,card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ size
    obtain ⟨x,eq⟩ := valid S small
    refine ⟨x,?_⟩
    intro p hp i
    rw [← code_bit node e idx M fin room]
    exact eq _ (mem_map.mpr ⟨(p,i),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩)
  choose msg ok using fun p => witness {p} (by rw [card_singleton]; exact Fintype.card_pos)
  let Y := fun p => encode node e (pad idx (msg p)) p
  obtain ⟨x,atData⟩ := combine_data node e idx msg
  have lines : ∀ p : Fin d → F, ∀ j : Fin d, ∃ y : Cells r d → Word b,
      ∀ t : F, encode node e y (Function.update p j t) = Y (Function.update p j t) := by
    intro p j
    let f := fun t : F => Function.update p j t
    obtain ⟨u,matchLine⟩ := witness (univ.image f) (card_image_le.trans (card_univ.le))
    refine ⟨pad idx u,?_⟩
    intro t
    exact inner_unique M pos dist (fun i => (matchLine (f t)
      (mem_image_of_mem _ (mem_univ _)) i).trans (ok (f t) _ (mem_singleton_self _) i).symm)
  have eq := interpolate node e Y (pad idx x) atData lines
  refine ⟨x,?_⟩
  funext u
  obtain ⟨⟨p,i⟩,rfl⟩ := fin.surjective u
  rw [code_bit,eq]
  exact ok p p (mem_singleton_self _) i

end Direct.Tensor
