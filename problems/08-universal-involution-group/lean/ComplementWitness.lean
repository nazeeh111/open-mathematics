import CayleyRelators
import ComplementCode
import SmallComplement

/-!
The 192 codes with nonconstant parity have explicit short witnesses.
Each witness is either the product of conjugates of distinct marks or
a commutator times a conjugate. The square-one and parity conditions
are proved in the ordinary rank-three group, before projection.
-/

namespace UniversalInvolutionGroup.ColourDescent.Small

open CayleyPaths CayleyRelators

structure Conj where
  mark : Comark
  byWord : List Comark

def Conj.letter (c : Conj) := F.conj (gen c.mark) (value (canonical 3) c.byWord)

def Conj.word (c : Conj) := c.byWord.reverse ++ [c.mark] ++ c.byWord

theorem Conj.spell (c : Conj) : value (canonical 3) c.word = c.letter := by
  have e : value (canonical 3) [c.mark] = gen c.mark := (canonical 3).oneMul (gen c.mark)
  unfold word
  rw [value_append, value_append, value_reverse, e, (canonical 3).assoc]
  rfl

theorem Conj.sq (c : Conj) : square mul c.letter = one :=
  F.conj_square_one (t := gen c.mark) ((canonical 3).genSq c.mark) _

theorem Conj.parity (c : Conj) : basis.p c.letter = 2 ^ c.mark.val :=
  (basis.conjugate_parity _ _).trans (basis.p_gen _)

theorem Conj.basis_parity (c : Conj) : basis.BasisParity c.letter := by
  rw [ThreeBasis.BasisParity, c.parity]
  exact (by decide : ∀ i : Fin 3, 2 ^ i.val = 1 ∨ 2 ^ i.val = 2 ∨ 2 ^ i.val = (4 : Nat)) c.mark

theorem Conj.different {c d : Conj} (h : c.mark ≠ d.mark) : basis.p c.letter ≠ basis.p d.letter := by
  rw [c.parity, d.parity]
  exact (by decide : ∀ i j : Fin 3, i ≠ j → (2 : Nat) ^ i.val ≠ 2 ^ j.val) _ _ h

inductive WitnessWord where
  | pair (p v : Conj)
  | triple (p q v : Conj)

def WitnessWord.word : WitnessWord → List Comark
  | .pair p v => p.word ++ v.word
  | .triple p q v =>
    let t := p.word ++ q.word
    (t ++ t) ++ v.word

def WitnessWord.valid : WitnessWord → Bool
  | .pair p v => decide (p.mark ≠ v.mark)
  | .triple p q v => decide (p.mark ≠ q.mark ∧ p.mark ≠ v.mark)

theorem WitnessWord.sound (u : WitnessWord) (h : u.valid = true) :
    basis.Witness (value (canonical 3) u.word) := by
  cases u with
  | pair p v =>
    have ne : p.mark ≠ v.mark := of_decide_eq_true h
    refine Or.inr (Or.inl ⟨_, _, p.sq, v.sq, p.basis_parity, v.basis_parity, Conj.different ne, ?_⟩)
    rw [word, value_append, p.spell, v.spell]
    rfl
  | triple p q v =>
    have ne : p.mark ≠ q.mark ∧ p.mark ≠ v.mark := of_decide_eq_true h
    refine Or.inr (Or.inr ⟨_, _, _, p.sq, q.sq, v.sq, p.basis_parity, q.basis_parity,
      v.basis_parity, Conj.different ne.1, Conj.different ne.2, ?_⟩)
    simp only [word, value_append, Conj.spell]
    rw [F.comm_eq_square (x := p.letter) (y := q.letter) p.sq q.sq]
    rfl

def codeNumber (u : Code) :=
  u.par + 8 * u.p.toNat + 16 * u.q.toNat + 32 * u.r.toNat + 64 * u.v.toNat + 128 * u.w.toNat

/- Each code has three five-bit fields. A final zero denotes a product,
   and a positive final field encodes one plus the last letter index. -/
def packed : Nat := 0x5240c5b100034ee101e2080000000042c074c0400390930104080000000030c0629c2002804188c408000000007840048c43028ab08024080000000020c042942003064300c510000000000ac1100c4503022301a0080000000010c0228c200526b089a010000000000bc008c84004e8918905100000000048c053282001d0b101e408000000005840031cc0035c92890208000000006980b61ce100109400c2080000000083c07330400150e08022080000000051002714e10058428a6008000000005a00290cc000d822882030000000006880470ce1006824002040000000007c012114c005024402a008000000001900b2b020039ae301a208000000000900901481020e91010310000000001340c31d0001551080c31000000000140093a840001420902310000000004a80e2150000ce4101070800000000410128a841004e2101e008000000003340e10d0004c0209c2708000000008081191c8100274080c708000000002280662900021cb301a408000000002200639c4001db1102620800000000188055c020020a9082a208000000000880600c410200208b0208000000001a4051482001c341010008000000002040010c4001c77100201000000000198052582000022080200800000000104020144000404080c008000

def choice : Nat → Conj
  | 0 => ⟨0, []⟩
  | 1 => ⟨1, []⟩
  | 2 => ⟨2, []⟩
  | 3 => ⟨1, [0]⟩
  | 4 => ⟨2, [0]⟩
  | 5 => ⟨0, [1]⟩
  | 6 => ⟨2, [1]⟩
  | 7 => ⟨0, [2]⟩
  | 8 => ⟨1, [2]⟩
  | 9 => ⟨2, [0, 1]⟩
  | 10 => ⟨1, [0, 2]⟩
  | 11 => ⟨2, [1, 0]⟩
  | 12 => ⟨0, [1, 2]⟩
  | 13 => ⟨1, [2, 0]⟩
  | 14 => ⟨0, [2, 1]⟩
  | 15 => ⟨2, [0, 1, 0]⟩
  | 16 => ⟨1, [0, 2, 0]⟩
  | 17 => ⟨2, [1, 0, 1]⟩
  | 18 => ⟨0, [1, 2, 1]⟩
  | 19 => ⟨1, [2, 0, 2]⟩
  | 20 => ⟨0, [2, 1, 2]⟩
  | 21 => ⟨2, [0, 1, 0, 1]⟩
  | 22 => ⟨1, [0, 2, 0, 2]⟩
  | 23 => ⟨0, [1, 2, 1, 2]⟩
  | _ => ⟨0, []⟩


def recipe (u : Code) : WitnessWord :=
  let n := packed >>> (15 * codeNumber u)
  let x := choice (n % 32)
  let y := choice ((n >>> 5) % 32)
  let z := (n >>> 10) % 32
  if z = 0 then .pair x y else .triple x y (choice (z-1))

def run (w : List Comark) := w.foldl Code.step Code.origin

def row (u : Code) : Prop :=
  1 ≤ u.par ∧ u.par ≤ 6 → (recipe u).valid = true ∧ run (recipe u).word = u

instance (u : Code) : Decidable (row u) := by unfold row; infer_instance

end UniversalInvolutionGroup.ColourDescent.Small
