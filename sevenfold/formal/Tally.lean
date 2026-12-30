import Counting

/-! Finite sums indexed from zero. This development uses no mathlib. -/
namespace Nets

def tally : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, h => tally n h + h n

variable {n m : Nat} {g h : Nat → Int}

theorem tally.ext (eq : ∀ i, i<n → g i = h i) : tally n g=tally n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun i a => eq i (by omega)),eq n (by omega)]

theorem tally.add (n : Nat) (g h : Nat → Int) :
    tally n (fun i => g i + h i) = tally n g + tally n h := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,tally,tally,ih]; omega

theorem tally.sub (n : Nat) (g h : Nat → Int) :
    tally n (fun i => g i - h i) = tally n g - tally n h := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,tally,tally,ih]; omega

theorem tally.const (n : Nat) (k : Int) :
    tally n (fun _ => k)=n*k := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,Int.ofNat_succ,Int.add_mul,Int.one_mul]

theorem tally.scale (n : Nat) (k : Int) (h : Nat → Int) :
    tally n (fun i => k*h i)=k*tally n h := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,tally,ih,Int.mul_add]

theorem tally.zero (n : Nat) : tally n (fun _ => 0)=0 := by
  simp [tally.const]

theorem tally.nonneg (h0 : ∀ i, i<n → 0 ≤ h i) : 0 ≤ tally n h := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have a := ih (fun i h => h0 i (by omega))
    have b := h0 n (by omega)
    rw [tally]; omega

theorem tally.sharp (h0 : ∀ i, i<n → 0 ≤ h i)
    (zero : tally n h=0) (i : Nat) (lt : i<n) : h i=0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lo : ∀ j, j<n → 0 ≤ h j := fun j h => h0 j (by omega)
    have a := tally.nonneg lo
    have b := h0 n (by omega)
    rw [tally] at zero
    by_cases e : i=n
    · subst i; omega
    · exact ih lo (by omega) (by omega)

theorem tally.unique (i : Nat) (k : Int) :
    tally n (fun j => if i=j then k else 0) = if i<n then k else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih]; split <;> split <;> split <;> omega

theorem tally.exchange (n m : Nat) (f : Nat → Nat → Int) :
    tally n (fun i => tally m (f i)) =
    tally m (fun j => tally n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [tally]
    exact (tally.zero _).symm
  | succ n ih =>
    rw [tally,ih]
    exact (tally.add m (fun j => tally n (fun i => f i j)) (f n)).symm

theorem tally.reindex (f : Nat → Nat) (lt : ∀ i, i<n → f i<n)
    (inv : ∀ i, i<n → f (f i) = i) (g : Nat → Int) :
    tally n (fun i => g (f i))=tally n g := by
  let term := fun i j => if f i=j then g j else 0
  calc
    _ = tally n (fun i => tally n (term i)) := by
      apply tally.ext
      intro i h
      have e : term i=(fun j => if f i=j then g (f i) else 0) := by
        funext j
        unfold term
        split <;> simp_all
      rw [e,tally.unique,if_pos (lt i h)]
    _ = _ := by
      rw [tally.exchange n n term]
      apply tally.ext
      intro j a
      have e : tally n (fun i => term i j) = tally n (fun i => if f j=i then g j else 0) := by
        apply tally.ext
        intro i b
        have iff : f i=j ↔ f j=i := by
          constructor
          · intro e; rw [← e,inv i b]
          · intro e; rw [← e,inv j a]
        simp only [term,iff]
      rw [e,tally.unique,if_pos (lt j a)]

theorem tally.restrict (a b : Nat) (h : a ≤ b)
   (q : Nat → Int) (zero : ∀ j, a≤j → j<b → q j=0) : tally b q=tally a q := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases t : a=b+1
    · rw [t]
    rw [tally, zero b (by omega) (by omega), Int.add_zero]
    exact ih (by omega) (fun i e d => zero i e (by omega))

end Nets
