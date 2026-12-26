import FormulaChart

/-! Completeness interface for the packed bounded program. -/
namespace Morgan.Packed
open Disk Sweep

def fitsInt (n : Nat) (s : Int) := -(width n : Int) ≤ s ∧ s ≤ (width n : Int)
def digit (n : Nat) (s : Int) := ((width n : Int) + s).toNat
def num (o : Outline) (x : Nat) := (o.pos x).toNat

@[simp] theorem encode_mid (n : Nat) : digit n 0 = width n := by simp [digit]
@[simp] theorem small0 (n : Nat) : fitsInt n 0 := by unfold fitsInt; omega

variable {n k i j m z t : Nat} {s b : Int} {o : Outline}
  {C : Nat → Prop}

theorem fit_enc (h : fitsInt n s) : digit n s < base n := by
  unfold fitsInt at h
  unfold digit base
  omega

theorem fit_neg (h : fitsInt n s) : fitsInt n (-s) := by unfold fitsInt at *; omega

theorem digits (h : fitsInt n s) : 2 * width n - digit n s = digit n (-s) := by
  unfold fitsInt at h
  unfold digit
  omega

def PortAt (C : Nat → Prop) (n k i j : Nat) (s : Int) := C (addr n k i j (digit n s))

structure Writer (o : Outline) (C : Nat → Prop) (n k : Nat) : Prop where
  len : o.size = width n
  turns : Turns o
  add : ∀ {i j m z t s}, Span o i j → fitsInt n s → m < 7 → z < width n → t < base n →
    Rows C (entry n k i j (digit n s) m z t (num o) o.atom) → PortAt C n k i j s

variable {x : Data}

theorem make_writer (a : Comb.Anchor x.v k)
    (intro : ∀ p u, p < last x.v.n + 1 → u < 7*base x.v.n*base x.v.n →
      Rows (UpTo x.v.n C) (x.req p u) → C p) :
    Writer (Comb.layout x.v k) C x.v.n k := by
  let o := Comb.layout x.v k
  let n := x.v.n
  have L := size_eq x.v k
  have anc : k < 2*n := by
    have q := a.index
    unfold Comb.Strip.period at q
    unfold n; omega
  refine ⟨L,Comb.turns a,?_⟩
  intro i j m z t s sp fs hm hz ht h
  have le : j ≤ width n := Nat.le_trans sp.mx (Nat.le_of_eq L)
  have lt := sp.lt
  have small : Small n k i j (digit n s) := ⟨anc,by omega,le,fit_enc fs⟩
  obtain ⟨b,em,ez,et⟩ := choose m hm (Nat.lt_trans hz (by unfold base; omega)) ht
  apply intro _ _ (Nat.lt_succ_of_lt small.bounds.2) b
  rw [request_port _ a small]
  unfold table
  dsimp only
  rw [em,ez,et]
  have di : x.dir k i = num o i := local_dir x a (by exact Nat.le_of_lt (Nat.lt_of_lt_of_le lt le))
  have dj : x.dir k j = num o j := local_dir x a le
  have gate : active n k i j (x.dir k) = 1 := by
    have odd : o.pos i ≠ o.pos j := sp.odd
    rw [active,times,times,times,less_iff,less_iff,less_iff,di,dj]
    refine ⟨⟨⟨anc,lt⟩,by omega⟩,?_⟩
    unfold num
    cases ei : o.pos i <;> cases ej : o.pos j <;> simp [ei,ej,same] at odd ⊢
  have ai := local_atom x a (i := i) (Nat.lt_of_lt_of_le lt le)
  have az := local_atom x a hz
  have helper (r u : Nat) (l : r < width n) (h : u < width n) :
      x.atom k (br (num o i) r u) = o.atom (br (num o i) r u) := by
    apply local_atom x a
    unfold br
    split <;> assumption
  have ii : i < width n := by omega
  have jj : j-1 < width n := by omega
  have ident : entry n k i j (digit n s) m z t (x.dir k) (x.atom k) =
      entry n k i j (digit n s) m z t (num o) o.atom := by
    simp only [entry,di,ai,az,helper _ _ ii jj,helper _ _ jj ii]
    rfl
  rw [ident,gate,Nat.one_mul]
  exact ⟨h.1,fun a link _ => h.2 a link⟩

def Free (o : Outline) (i j : Nat) (s : Int) :=
  ∀ C n k, Writer o C n k → PortAt C n k i j s

def Budgeted (o : Outline) (s : Int) := -(o.size : Int) ≤ s ∧ s ≤ (o.size : Int)

theorem Writer.money (w : Writer o C n k) (h : Budgeted o s) : fitsInt n s := by
  unfold Budgeted at h
  rwa [w.len] at h

theorem Writer.hi (w : Writer o C n k) (h : Span o i j) : i < width n := by
  have := h.lt
  have := h.mx
  have := w.len
  omega

theorem Writer.zero (w : Writer o C n k) (h : Free o i j 0) :
    C (addr n k i j (width n)) := by simpa [PortAt] using h C n k w

theorem Writer.mark (w : Writer o C n k) (sp : Span o i j) (b : Budgeted o s)
    (hm : m < 7) (hz : z < o.size) (ht : t < base n)
    (e : Rows C (entry n k i j (digit n s) m z t (num o) o.atom)) : PortAt C n k i j s :=
  w.add sp (w.money b) hm (by rwa [← w.len]) ht e

end Morgan.Packed
