import BitRead
import UniformVerifier

/-! A verifier with bit access only. A witness may use N*N bits.
The sum of row i is the rank of cell i. No semantic assumption on
the supplied matrix is made. -/
namespace ThreeRows.Bounded.Bits
open Columns Scan

def labels (w : Word) := w.map Bool.toNat

def cells (w : Word) := limit (labels w)

theorem cells_eq (w : Word) : cells w = 3*((w.size+3)/5) := by
  simp [cells,limit,cols,labels]

theorem label_at (w : Word) (i : Nat) : Scan.get (labels w) i = digit w i := by
  by_cases h : i < w.size
  · simp [Scan.get,labels,digit,h]
  · simp [Scan.get,labels,digit,Array.getElem?_eq_none,Nat.le_of_not_gt h,h] <;> rfl

def ranks (w z : Word) :=
  Array.ofFn fun i : Fin (cells w) =>
    sums (fun j => digit z (cells w*i.val+j)) (cells w)

theorem rank_at (w z : Word) (i : Nat) :
    Scan.get (ranks w z) i = if i < cells w then
      sums (fun j => digit z (cells w*i+j)) (cells w) else 0 := by
  by_cases h : i < cells w
  · simp [Scan.get,ranks,h]
  · simp [Scan.get,ranks,h,Array.getElem?_eq_none,Nat.le_of_not_gt h]

/-- The canonical encoding sets the first r bits of a row for rank r. -/
def matrix (r : Array Nat) : Word :=
  Array.ofFn fun k : Fin (r.size*r.size) =>
    decide (k.val%r.size < Scan.get r (k.val/r.size))

theorem recover {w : Word} {r : Array Nat}
    (len : r.size = cells w) (small : ∀ i ∈ r, i < r.size) :
    ranks w (matrix r) = r := by
  apply Array.ext
  · simp [ranks,len]
  · intro i _ hi
    simp only [ranks,Array.getElem_ofFn]
    rw [← len]
    refine (sums_eq _ _ (fun j => flag (j < r[i])) ?_).trans ?_
    · intro j hj
      have pos : 0 < r.size := by omega
      have h : r.size*i+j < (matrix r).size := by
        rw [matrix,Array.size_ofFn]
        calc
          _ < r.size*i+r.size := Nat.add_lt_add_left hj _
          _ = r.size*(i+1) := (Nat.mul_succ _ _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ hi
      rw [in_range h]
      simp only [matrix,Array.getElem_ofFn,Nat.mul_add_div pos,Nat.div_eq_of_lt hj,
        Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.add_zero,get_at hi]
      by_cases u : j < r[i] <;> simp [u,flag]
    · rw [count_lt,Nat.min_eq_left (Nat.le_of_lt (small _ (Array.getElem_mem hi)))]

def inputPair (x : Word × Word) := tape x.1 x.2
def byRanks (x : Word × Word) := witnessTape (labels x.1) (ranks x.1 x.2)

theorem read_witness : Access inputPair byRanks := by
  let ρ := state inputPair
  have size : Calc ρ (fun x => x.1.1.size) :=
    Calc.read 0 (Calc.k ρ 0) (Calc.k ρ 0) (Calc.k ρ 0)
  have n : Calc ρ (fun x => cells x.1.1) :=
    ((Calc.k ρ 3).mul ((size.add (Calc.k ρ 3)).div (Calc.k ρ 5))).congr
      (fun x => (cells_eq _).symm)
  intro k i j m hi _ _
  match k with
  | 0 =>
    exact size.congr (fun x => by simp [byRanks,witnessTape,labels])
  | 1 =>
    exact n.congr (fun x => by simp [byRanks,witnessTape,ranks,cells])
  | 2 =>
    have z : Calc ρ (fun x => digit x.1.1 (i x)) :=
      Calc.read 1 hi (Calc.k ρ 0) (Calc.k ρ 0)
    exact (minimum z (Calc.k ρ 2)).congr (fun x => by simp [byRanks,witnessTape,label_at])
  | 3 =>
    have v : Calc (under ρ) (fun x => digit x.1.1.2 (cells x.1.1.1*i x.1+x.2)) :=
      Calc.read 2 ((n.up.mul hi.up).add (Calc.index ρ)) (Calc.k _ 0) (Calc.k _ 0)
    have s := n.sum (f := fun x u => digit x.1.2 (cells x.1.1*i x+u)) v
    exact (minimum ((hi.lt n).ite s (Calc.k ρ 0)) n).congr
      (fun x => by simp [byRanks,witnessTape,value,rank_at,cells])
  | _+4 => exact Calc.k ρ 0

theorem verifier :
    ∃ (c : Code) (p : Poly), ∀ w : Word,
      (∀ z, c.cost (initial (tape w z)) ≤ p.atN (w.size+1) ∧
        (c.val (initial (tape w z)) = 1 ↔ Witness.verify (labels w) (ranks w z) = true)) ∧
      (accepts (labels w) ↔ ∃ z : Word, z.size ≤ (2*w.size)^2 ∧
        c.val (initial (tape w z)) = 1) := by
  obtain ⟨d,_,hd⟩ := polynomial_verifier
  obtain ⟨c,hc⟩ := read_witness.code d
  refine ⟨c,c.bound,fun w => ?_⟩
  have check (z : Word) : c.val (initial (tape w z)) = 1 ↔
      Witness.verify (labels w) (ranks w z) = true := by
    have e : c.val (initial (tape w z)) =
        d.val (initial (witnessTape (labels w) (ranks w z))) := hc (w,z) _
    rw [e]
    exact ((hd _).1 _).2
  refine ⟨fun z => ⟨c.polynomial (small w z), check z⟩,?_⟩
  rw [Witness.verify_iff]
  constructor
  · rintro ⟨r,ok⟩
    have b := Witness.linear _ _ ok
    have len : r.size = cells w := b.1
    have l : r.size ≤ 2*w.size := by simpa [labels] using b.2.1
    refine ⟨matrix r,?_,(check _).mpr ?_⟩
    · rw [matrix,Array.size_ofFn,Nat.pow_two]
      exact Nat.mul_le_mul l l
    · rwa [recover len b.2.2]
  · rintro ⟨z,_,ok⟩
    exact ⟨_,(check z).mp ok⟩

end ThreeRows.Bounded.Bits
