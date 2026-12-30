import AxisChange
import Mathlib.Data.Nat.Find

/-! Transport a layout with fixed orientation labels.  On each axis we
preserve every ordered separation of the old coordinates.  The earliest
possible new coordinates come from actual chains of those separations.
The maximum over all fitting sums bounds the length of every chain. -/

namespace PalletLoading.Support
open AxisChange

variable {W H A B a b c d u v r s n : ℕ}

/-- The support value is exactly the least sufficient wall. -/
theorem wall_iff (ha : 0<a) (hb : 0<b) :
    FitsInto W a b A c d ↔ liftAt a b c d W ≤ A :=
  ⟨fun h => within h le_rfl, fun h _ _ f => (members ha hb f).trans h⟩

/-- Interchanging both pairs of side labels preserves the comparison. -/
theorem exchange (p : FitsInto W a b A c d) : FitsInto W b a A d c := by
  intro i j hij
  rw [add_comm] at hij ⊢
  exact p j i hij

variable {x f : Fin n → ℕ} {o : Fin n → Bool}

/-- The old order on intervals along one axis. All these inequalities
must survive, even when two rectangles are also separated on the other axis. -/
def Preserves (a b c d : ℕ) (o : Fin n → Bool) (x f : Fin n → ℕ) : Prop :=
  ∀ i j, x i + size a b (o i) ≤ x j → f i + size c d (o i) ≤ f j

/-- A path to interval i has length t in the new dimensions. The last
interval contributes only upon taking the next step out of i. -/
inductive Path (a b c d : ℕ) (o : Fin n → Bool) (x : Fin n → ℕ) :
    Fin n → ℕ → Prop where
  | start (i) : Path a b c d o x i 0
  | next {i j t} : Path a b c d o x i t → x i + size a b (o i) ≤ x j →
      Path a b c d o x j (t + size c d (o i))

theorem Path.bound {i : Fin n} {t : ℕ} (p : Path a b c d o x i t)
    (h : Preserves a b c d o x f) : t ≤ f i := by
  induction p with
  | start => exact Nat.zero_le _
  | next _ e ih => exact (Nat.add_le_add_right ih _).trans (h _ _ e)

/-- Each coordinate is attained by a longest chain. Together they form
the coordinatewise least assignment that respects all old precedences. -/
theorem longest (ha : 0<a) (hb : 0<b) (wall : FitsInto W a b A c d)
    (inside : ∀ i, x i + size a b (o i) ≤ W) :
    ∃ f : Fin n → ℕ, Preserves a b c d o x f ∧
      (∀ i, f i + size c d (o i) ≤ A) ∧
      (∀ i, Path a b c d o x i (f i)) ∧
      ∀ g, Preserves a b c d o x g → ∀ i, f i ≤ g i := by
  classical
  let upper (i : Fin n) := liftAt a b c d (x i)
  have feasible : Preserves a b c d o x upper :=
    fun i _ e => step ha hb (o i) e
  let f (i : Fin n) := Nat.findGreatest (Path a b c d o x i) (upper i)
  have attained (i : Fin n) : Path a b c d o x i (f i) :=
    Nat.findGreatest_spec (Nat.zero_le (upper i)) (.start i)
  have minimal (g) (hg : Preserves a b c d o x g) (i) : f i ≤ g i :=
    (attained i).bound hg
  refine ⟨f,?_,?_,attained,minimal⟩
  · intro i j e
    have p := (attained i).next e
    exact Nat.le_findGreatest (p.bound feasible) p
  · intro i
    have h : upper i + size c d (o i) ≤ liftAt a b c d W :=
      step ha hb (o i) (inside i)
    exact (Nat.add_le_add_right (minimal upper feasible i) _).trans
      (h.trans (within wall le_rfl))

/-- Widths and heights for each orientation may change independently.
The boolean label of each individual tile stays fixed. -/
theorem transport (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (w : FitsInto W a b A u v) (h : FitsInto H c d B r s)
    (pack : Oriented W H a b c d o) : Oriented A B u v r s o := by
  obtain ⟨x,y,fit,sep⟩ := pack
  obtain ⟨f,hf,fx,_⟩ := longest (x:=x) (o:=o) ha hb w (fun i => (fit i).1)
  obtain ⟨g,hg,gy,_⟩ := longest (x:=y) (o:=o) hc hd h (fun i => (fit i).2)
  refine ⟨f,g,fun i => ⟨fx i,gy i⟩,?_⟩
  intro i j ne
  exact (sep i j ne).imp (hf i j) (Or.imp (hf j i) (Or.imp (hg i j) (hg j i)))

/-- One orientation vector works at once for every independent pair
of changes. The true shape goes from a by b to u by s. The false shape
goes from b by a to v by r. -/
theorem simultaneous (ha : 0<a) (hb : 0<b) (pack : RealPacks W H a b n) :
    ∃ o : Fin n → Bool, Oriented W H a b b a o ∧
      ∀ A B u v r s, FitsInto W a b A u v → FitsInto H a b B r s →
        Oriented A B u v s r o := by
  obtain ⟨o,p⟩ := original.mp pack
  exact ⟨o,p,fun _ _ _ _ _ _ w h => transport ha hb hb ha w (exchange h) p⟩

#print axioms wall_iff
#print axioms longest
#print axioms transport
#print axioms simultaneous
end PalletLoading.Support
