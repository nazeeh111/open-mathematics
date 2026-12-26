import FormulaChart
import InputArithmetic

/-! Compass symbols as expressions on the actual crease bits. -/
namespace Morgan.Packed
open Comb ThreeRows.Bounded.Bits

def strip (w : Word) : Strip where
  n := columns w
  dir i := mid w i == mid w 0
  hit i := north w i == mid w i

variable {w : Word} {r i k : Nat}

theorem strip_len (w : Word) : (strip w).period = 2*columns w := by
  simp only [Strip.period,strip]
  omega

theorem natural (n m : Nat) : same n m = (n == m).toNat := by
  by_cases e : n = m
  · simp [same,e]
  have p : (n == m) = false := beq_eq_false_iff_ne.mpr e
  simp [p,same,e]

theorem directed (w : Word) (r : Nat) : go w r = (direction (strip w) r).toNat := by
  unfold go direction
  simp only [mirrorSlot,strip_len]
  by_cases eq : r < columns w
  · simpa [strip,less,eq,br] using natural (mid w r) (mid w 0)
  simp [strip,less,eq,br,natural]
  cases mid w (2*columns w-1-r) == mid w 0 <;> rfl

theorem same_bit {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    same a b = same (a == c).toNat (b == c).toNat := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> rfl

private theorem printed (f p q h : Bool) :
    br (same p.toNat q.toNat) h.toNat (3-same f.toNat (same h.toNat p.toNat)) =
      glyph f p q h := by
  cases f <;> cases p <;> cases q <;> cases h <;> rfl

theorem read_symbol (w : Word) (r : Nat) (b : r < (strip w).period) :
    symbol w r = token (strip w) r := by
  by_cases left : r = 0
  · subst r
    simp [symbol,token,br,same]
  by_cases far : r = columns w
  · simp [symbol,token,br,same,far,strip]
  let c := if r < columns w then r else 2*columns w-r
  have hc : 0 < c ∧ c ≤ columns w := by
    rw [strip_len] at b
    unfold c
    split <;> omega
  have cr : br (less r (columns w)) r (2*columns w-r) = c := by
    by_cases t : r < columns w <;> simp [br,less,c,t]
  have se : same (mid w (c-1)) (mid w c) =
      same ((strip w).dir (c-1)).toNat ((strip w).dir c).toNat :=
    same_bit (binary w _) (binary w _) (binary w _)
  have fw : go w (c-1) = ((strip w).dir (c-1)).toNat := by
    rw [directed,(outbound (v := strip w) (i := c-1) (by change _ < columns w; omega)).2.1]
  have cmp : less r (columns w) = (decide (r < columns w)).toNat := by
    by_cases x : r < columns w <;> simp [x,less]
  have ok : same r 0 + same r (columns w) = 0 := by simp [same,left,far]
  have nc : ¬ (r = 0 ∨ r = (strip w).n) := by simp [left,far,strip]
  unfold symbol token
  dsimp only
  rw [ok,cr,if_neg nc,strip_len]
  change br 0 3 _ = glyph (decide (r < columns w))
    ((strip w).dir (c-1)) ((strip w).dir c) ((strip w).hit (c-1))
  rw [se,fw,cmp,natural (north w (c-1))]
  exact printed _ _ _ ((strip w).hit (c-1))

def data (w : Word) : Data where
  v := strip w
  length := w.size
  corner := symbol w
  right := go w
  valid := vertex w
  dir_eq := fun r _ => directed w r
  glyph_eq := read_symbol w

end Morgan.Packed
