import PowerDomain

/-!
Products of conditional generators. A factor (i,b) is active in exactly
those positions k for which the kth bit of b is set. The group equalities
below are pointwise and hence independent of the chosen batch size.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

set_option exponentiation.threshold 512

abbrev Factor := Index × Nat
abbrev Factors := List Factor

variable {A : Type} (C : Coordinates table A) (k : Nat)
local infixr:70 " * " => C.G.mul

def gen (u : Factor) : A := condGen C u.1 (u.2.testBit k)
def value : Factors → A
  | [] => C.G.one
  | u :: s => gen C k u * value s

theorem value_append (s t : Factors) :
    value C k (s ++ t) = value C k s * value C k t := by
  induction s with
  | nil => exact (C.G.oneMul _).symm
  | cons u s ih => rw [List.cons_append, value, ih, value, C.G.assoc]

theorem gen_inv (u : Factor) : C.G.inv (gen C k u) = gen C k u := by
  apply C.G.inverse_unique
  cases e : u.2.testBit k
  · simpa [gen, condGen, e] using C.G.oneMul C.G.one
  · simpa [gen, condGen, e, square] using C.sq u.1

theorem value_reverse (s : Factors) :
    value C k s.reverse = C.G.inv (value C k s) := by
  induction s with
  | nil => exact (C.G.inverse_unique (C.G.oneMul C.G.one)).symm
  | cons u s ih =>
    simp only [List.reverse_cons, value_append, value, C.G.inv_mul, ih, gen_inv, C.G.mulOne]

def normal (a : Index → Nat) (s : List Index) : Factors :=
  s.map fun i => (i,a i)

theorem value_normal (a : Index → Nat) (s : List Index) :
    value C k (normal a s) = eval C.G C.g (s.filter (fun i => (a i).testBit k)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change value C k ((i,a i) :: normal a s) = _
    rw [value, ih, List.filter_cons]
    cases h : (a i).testBit k <;> simp [gen, condGen, h, eval, C.G.oneMul]

theorem value_input (a : Index → Nat) :
    value C k (normal a letters) = repr C.G C.g (input (Grid.bit a k)) := by
  rw [value_normal, repr, word]
  exact congrArg (eval C.G C.g)
    (List.filter_congr (fun i _ => (input_bit (Grid.bit a k) i).symm))

theorem encode_input (x : Index → Bool) (i : Index) :
    atBit i (C.encode (repr C.G C.g (input x))).val = x i := by
  let m : Fin (2^268) := ⟨input x % 2^268, Nat.mod_lt _ (Nat.two_pow_pos 268)⟩
  have hb (j : Index) : m.val.testBit j.val = (input x).testBit j.val := by
    simp only [m, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]
  have e : word 268 (input x) = word 268 m.val :=
    List.filter_congr (fun j _ => (hb j).symm)
  unfold repr
  rw [e]
  change atBit i (C.encode (repr C.G C.g m.val)).val = x i
  rw [C.encode_decode]
  exact (hb i).trans (input_bit x i)

theorem repr_bits (v : A) :
    repr C.G C.g (input (fun i => atBit i (C.encode v).val)) = v := by
  have he : word 268 (input (fun i => atBit i (C.encode v).val)) = word 268 (C.encode v).val :=
    List.filter_congr (fun i _ => input_bit _ i)
  rw [repr, he]
  exact C.decode_encode v

theorem gen_commutes {u z : Factor}
    (large : 10 < table.weight u.1 + table.weight z.1) :
    C.G.Commutes (gen C k u) (gen C k z) := by
  have comm {i j : Index} (le : i.val < j.val) (h : 10 < table.weight j + table.weight i) :
      C.G.Commutes (C.g j) (C.g i) := by
    apply C.G.comm_eq_one_iff.mp
    rw [C.row j i le, repr, table_empty le h]
    rfl
  have both : C.G.Commutes (C.g u.1) (C.g z.1) := by
    rcases Nat.lt_trichotomy u.1.val z.1.val with h | h | h
    · exact (comm h (by omega)).symm
    · rw [Fin.ext h]
      exact rfl
    · exact comm h large
  cases hu : u.2.testBit k <;> cases hz : z.2.testBit k <;>
    simp [gen, condGen, hu, hz, GroupLaws.Commutes, C.G.oneMul, C.G.mulOne] <;> exact both

theorem gen_commutes_value {u : Factor} {s : Factors}
    (large : ∀ z ∈ s, 10 < table.weight u.1 + table.weight z.1) :
    C.G.Commutes (gen C k u) (value C k s) := by
  induction s with
  | nil => exact (C.G.mulOne _).trans (C.G.oneMul _).symm
  | cons v s ih =>
    exact C.G.commutes_mul (gen_commutes C k (large v List.mem_cons_self))
      (ih (fun z hz => large z (List.mem_cons_of_mem _ hz)))

end UniversalInvolutionGroup.PC.Power.Batch
