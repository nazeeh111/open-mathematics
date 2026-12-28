import Direct.ProbeCap
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.EquivFin

/-! Binary predicates on blocks for a grid graph. A column can be
encoded in floor(log₂ h)+1 bits. Extra strings decode to column zero.
Unused ordered pairs of rows contribute a vacuous predicate. -/

open Finset
open scoped Classical
noncomputable section

namespace Direct.Probe.Block

variable {h b a : ℕ} {V : Type}

abbrev Row (b : ℕ) (V : Type) := Fin b → V
abbrev Bits (h b : ℕ) (V : Type) := Fin (h*b) → V

def block (x : Bits h b V) (i : Fin h) : Row b V :=
  fun j => x (finProdFinEquiv (i,j))

def pack (w : Fin h → Row b V) : Bits h b V :=
  fun j => w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

def read (out : Row b V → Fin h) (x : Bits h b V) : Assignment h :=
  fun i => out (block x i)

theorem onto (out : Row b V → Fin h) (all : Function.Surjective out) :
    Function.Surjective (read out) := by
  intro y
  choose w hw using (fun i => all (y i))
  refine ⟨pack w,?_⟩
  funext i
  have E : block (pack w) i = w i := by funext j; simp [pack,block]
  exact (congrArg out E).trans (hw i)

theorem decode_exists [Fintype V] (two : Fintype.card V = 2)
    (pos : 0 < h) (size : h ≤ 2^b) :
    ∃ out : Row b V → Fin h, Function.Surjective out := by
  let E := Fintype.equivFin (Row b V)
  have enough : h ≤ Fintype.card (Row b V) := by simpa [Row,Fintype.card_fun,two] using size
  refine ⟨fun u => if e : (E u).val < h then ⟨_,e⟩ else ⟨0,pos⟩,?_⟩
  intro i
  refine ⟨E.symm (Fin.castLE enough i),?_⟩
  simp [i.isLt]

def rows (j : Fin (h*h)) : Fin h × Fin h := finProdFinEquiv.symm j

def edgeTest (G : Graph h) (out : Row b V → Fin h) (j : Fin (h*h))
    (x : Bits h b V) : Prop :=
  (rows j).1 < (rows j).2 →
    G (((rows j).1,read out x (rows j).1), ((rows j).2,read out x (rows j).2)) = true

def coords (b : ℕ) (i : Fin h) : Finset (Fin (h*b)) :=
  univ.image (fun j => finProdFinEquiv (i,j))

def inputs (b : ℕ) (j : Fin (h*h)) : Finset (Fin (h*b)) :=
  coords b (rows j).1 ∪ coords b (rows j).2

theorem exact_graph (G : Graph h) (out : Row b V → Fin h) (x : Bits h b V) :
    (∀ j, edgeTest G out j x) ↔ Clique G (read out x) := by
  constructor
  · intro good i j; simpa [edgeTest,rows] using good (finProdFinEquiv (i,j))
  exact fun sol j => sol _ _

theorem sat (G : Graph h) (out : Row b V → Fin h) (all : Function.Surjective out) :
    (∃ x, ∀ j, edgeTest G out j x) ↔ ∃ w, Clique G w := by
  constructor
  · rintro ⟨x,hx⟩; exact ⟨_, (exact_graph G out x).mp hx⟩
  rintro ⟨w,hw⟩
  obtain ⟨x,rfl⟩ := onto out all w
  exact ⟨x,(exact_graph G out x).mpr hw⟩

theorem input_bound (enough : 2*b ≤ a) (j : Fin (h*h)) : (inputs b j).card ≤ a := by
  have one : ∀ i : Fin h, (coords b i).card ≤ b := fun i => card_image_le.trans (by simp)
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add (one _) (one _)).trans (by simpa [two_mul] using enough)

theorem uses (G : Graph h) (out : Row b V → Fin h) (j : Fin (h*h))
    (x y : Bits h b V) (agree : ∀ i ∈ inputs b j, x i = y i) :
    edgeTest G out j x → edgeTest G out j y := by
  have same : ∀ i, coords b i ⊆ inputs b j → read out x i = read out y i := by
    intro i sub
    apply congrArg out
    funext u
    exact agree _ (sub (mem_image.mpr ⟨u,mem_univ _,rfl⟩))
  unfold edgeTest
  rw [same _ (subset_union_left (s₁ := coords b (rows j).1)),same _ (subset_union_right (s₂ := coords b (rows j).2))]
  exact id

def width (h : ℕ) := Nat.log 2 h + 1

theorem grow (j : ℕ) (hj : 16 ≤ j) : 8*(j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction
  · decide
  rename_i j lo ih
  have diff := Nat.mul_le_mul_left j lo
  rw [pow_succ 2 j]
  nlinarith only [ih,diff,lo]

theorem room (large : 2^16 ≤ h) (scope : h * width h ≤ a^3) :
    2 * width h ≤ a := by
  have lo := Nat.le_log_of_pow_le (by decide : 1 < 2) large
  have fit : 8 * (width h)^2 ≤ h := (grow _ lo).trans (Nat.pow_log_le_self 2 (by omega))
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  apply le_trans _ scope
  rw [mul_pow,pow_succ (width h) 2]
  simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (width h) fit

theorem scale {n c : ℕ} (large : 2 ≤ h)
    (l : Nat.log 2 n * Nat.log 2 (h * width h) ≤ 2*c*(h * width h)) :
    Nat.log 2 n ≤ 4*c*h := by
  have pos := Nat.log_pos (by decide : 1 < 2) large
  have hm : h ≤ h * width h := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have le := Nat.log_mono_right (b := 2) hm
  have step : width h ≤ 2 * Nat.log 2 (h * width h) := by unfold width at le ⊢; omega
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le le)
  apply le_trans l
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left h step)).trans_eq (by ring)

end Direct.Probe.Block
