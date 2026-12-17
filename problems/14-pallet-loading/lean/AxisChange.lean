import Normalize
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-!
A change of the two lengths on either axis. Every nonnegative combination
under the old wall must fit under the new one. This also permits changing
only heights and keeping the two widths. The orientation function is fixed
throughout, so the two orientation counts are preserved.
-/
namespace PalletLoading.AxisChange

open Finset

/-- A comparison of one-dimensional profiles. -/
def FitsInto (S a b T c d : ℕ) : Prop :=
  ∀ i j : ℕ, i*a+j*b ≤ S → i*c+j*d ≤ T

/-- The actual transformed coordinate before imposing the target wall. -/
def liftAt (a b c d x : ℕ) : ℕ :=
  ((range (x+1) ×ˢ range (x+1)).filter (fun z : ℕ × ℕ => z.1*a+z.2*b ≤ x)).sup
    (fun z => z.1*c+z.2*d)

variable {S a b T c d x y : ℕ}

theorem members {i j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (fit : i*a+j*b ≤ x) : i*c+j*d ≤ liftAt a b c d x := by
  have hi : i ≤ i*a := Nat.le_mul_of_pos_right _ ha
  have hj : j ≤ j*b := Nat.le_mul_of_pos_right _ hb
  unfold liftAt
  exact Finset.le_sup (f:=fun z : ℕ × ℕ => z.1*c+z.2*d)
    (show (i,j) ∈ _ from by simp only [mem_filter, mem_product, mem_range]; exact ⟨⟨by omega,by omega⟩,fit⟩)

theorem within (p : FitsInto S a b T c d) (h : x ≤ S) :
    liftAt a b c d x ≤ T := by
  unfold liftAt
  apply Finset.sup_le
  intro z hz
  exact p _ _ (le_trans (mem_filter.mp hz).2 h)

theorem extend (ha : 0 < a) (hb : 0 < b) {i j : ℕ}
    (e : x+(i*a+j*b) ≤ y) :
    liftAt a b c d x+(i*c+j*d) ≤ liftAt a b c d y := by
  have base : i*c+j*d ≤ liftAt a b c d y := members ha hb (by omega)
  refine Nat.add_le_of_le_sub base ?_
  conv_lhs => unfold liftAt
  apply Finset.sup_le
  intro z hz
  obtain ⟨_,hh⟩ := mem_filter.mp hz
  have g := members (i:=z.1+i) (j:=z.2+j) (c:=c) (d:=d) (x:=y) ha hb
  simp only [Nat.add_mul] at g
  have h := g (by omega)
  omega

def size (a b : ℕ) (v : Bool) := if v then a else b

theorem step (ha : 0<a) (hb : 0<b) (v : Bool)
    (e : x+size a b v ≤ y) :
    liftAt a b c d x+size c d v ≤ liftAt a b c d y := by
  cases v with
  | true =>
    simpa [size] using extend (c:=c) (d:=d) (i:=1) (j:=0)
      (x:=x) (y:=y) ha hb (by simpa [size] using e)
  | false =>
    simpa [size] using extend (c:=c) (d:=d) (i:=0) (j:=1)
      (x:=x) (y:=y) ha hb (by simpa [size] using e)

variable {W H A B e f g h n : ℕ}

/-- Both tile shapes may have arbitrary dimensions here. Shape true has
dimensions a × c and shape false has dimensions b × d. -/
def Oriented (W H a b c d : ℕ) (o : Fin n → Bool) : Prop :=
  ∃ x y : Fin n → ℕ,
    (∀ i, x i + size a b (o i) ≤ W ∧ y i + size c d (o i) ≤ H) ∧
    ∀ i j, i ≠ j → x i + size a b (o i) ≤ x j ∨ x j + size a b (o j) ≤ x i ∨
      y i + size c d (o i) ≤ y j ∨ y j + size c d (o j) ≤ y i

theorem change (o : Fin n → Bool)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (pw : FitsInto W a b A e f) (ph : FitsInto H c d B g h)
    (p : Oriented W H a b c d o) : Oriented A B e f g h o := by
  obtain ⟨x,y,fit,sep⟩ := p
  refine ⟨fun i => liftAt a b e f (x i), fun i => liftAt c d g h (y i), ?_, ?_⟩
  · intro i
    exact ⟨le_trans (step ha hb (o i) (fit i).1) (within pw le_rfl),
      le_trans (step hc hd (o i) (fit i).2) (within ph le_rfl)⟩
  · intro i j hne
    exact (sep i j hne).imp (step ha hb (o i)) (Or.imp (step ha hb (o j))
      (Or.imp (step hc hd (o i)) (step hc hd (o j))))

theorem original :
    RealPacks W H a b n ↔ ∃ o : Fin n → Bool, Oriented W H a b b a o := by
  rw [real_iff_nat]
  constructor
  · rintro ⟨w,t,x,y,shape,fit,sep⟩
    let o : Fin n → Bool := fun i => decide (w i = a ∧ t i = b)
    have sides (i : Fin n) : size a b (o i) = w i ∧ size b a (o i) = t i := by
      by_cases e : w i = a ∧ t i = b
      · simp only [size,o,decide_eq_true e, if_true]
        exact ⟨e.1.symm,e.2.symm⟩
      · have u := (shape i).resolve_left e
        simp only [size,o,decide_eq_false e, Bool.false_eq_true, if_false]
        exact ⟨u.1.symm,u.2.symm⟩
    refine ⟨o,x,y,?_,?_⟩
    · intro i
      rw [(sides i).1,(sides i).2]
      exact fit i
    · intro i j hne
      rw [(sides i).1,(sides i).2,(sides j).1,(sides j).2]
      exact sep i j hne
  · rintro ⟨o,x,y,fit,sep⟩
    refine ⟨fun i => size a b (o i), fun i => size b a (o i), x,y,?_,fit,sep⟩
    intro i
    cases hi : o i <;> simp [size, hi]

theorem transfer (ha : 0 < a) (hb : 0 < b)
    (pw : FitsInto W a b A c d) (ph : FitsInto H a b B c d)
    (p : RealPacks W H a b n) : RealPacks A B c d n := by
  obtain ⟨o,po⟩ := original.mp p
  apply original.mpr
  refine ⟨o, change o ha hb hb ha pw ?_ po⟩
  intro i j hi
  rw [add_comm] at hi ⊢
  exact ph _ _ hi

/-- Agreement of the two partition families gives the same answers at every
count. Neither the number of tiles nor either board length is bounded. -/
theorem equivalent (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (pw : ∀ i j : ℕ, i*a+j*b ≤ W ↔ i*c+j*d ≤ A)
    (ph : ∀ i j : ℕ, i*a+j*b ≤ H ↔ i*c+j*d ≤ B) :
    RealPacks W H a b n ↔ RealPacks A B c d n :=
  ⟨transfer ha hb (fun i j => (pw i j).mp) (fun i j => (ph i j).mp),
   transfer hc hd (fun i j => (pw i j).mpr) (fun i j => (ph i j).mpr)⟩

/-- A wall need not support every old chain at equality. It suffices to
give the two one-sided floor entries at each possible number of long tiles. -/
theorem profiles (ha : 0 < a) (hb : 0 < b)
    (plength : S/b ≤ T/d)
    (counts : ∀ i : ℕ, i ≤ S/b → (S-i*b)/a ≤ (T-i*d)/c)
    (hc : 0 < c) : FitsInto S a b T c d := by
  intro i j hfit
  have hj : j ≤ S/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hi : i ≤ (S-j*b)/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  have hl := (Nat.le_div_iff_mul_le hc).mp (le_trans hi (counts j hj))
  have hr := le_trans (Nat.mul_le_mul_right d (le_trans hj plength)) (Nat.div_mul_le_self T d)
  omega

/-- The special vertical replacement in the one-band theorem. No coprimality
is needed. The two converted tile heights are 2 and 2D+1. -/
theorem mixed_levels (D N r : ℕ) (ha : 0 < a)
    (hs : b = D*a + r) (hr : 0 < r) (hr' : 2*r < a)
    (hu : N*a < 3*b) (o : Fin n → Bool) :
    Oriented W (b+N*a) b a a b o ↔
    Oriented W (2*D+1+2*N) b a 2 (2*D+1) o := by
  have hb : 0 < b := by omega
  have idw : FitsInto W b a W b a := fun _ _ h => h
  have hh (i j : ℕ) : i*a+j*b ≤ b+N*a ↔ i*2+j*(2*D+1) ≤ 2*D+1+2*N := by
    by_cases hj : j ≤ 3
    · have left (k : ℕ) : k*a ≤ N*a ↔ k ≤ N := Nat.mul_le_mul_right_iff ha
      have lt (k : ℕ) (u : k<N) : k*a+a ≤ N*a := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ u
      subst b
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl | rfl
      · by_cases h : i ≤ N+D
        · have m := Nat.mul_le_mul_right a h
          rw [Nat.add_mul] at m
          omega
        · have m := Nat.mul_le_mul_right a (show N+D+1 ≤ i from by omega)
          rw [Nat.succ_mul,Nat.add_mul] at m
          omega
      · have := left i
        omega
      · by_cases h : i+D<N
        · have m := lt (i+D) h
          rw [Nat.add_mul] at m
          omega
        · have m := Nat.mul_le_mul_right a (show N ≤ i+D from by omega)
          rw [Nat.add_mul] at m
          omega
      · by_cases h : i+D+D<N
        · have m := lt (i+D+D) h
          rw [Nat.add_mul,Nat.add_mul] at m
          omega
        · have m := Nat.mul_le_mul_right a (show N ≤ i+D+D from by omega)
          rw [Nat.add_mul,Nat.add_mul] at m
          omega
    · have hN : N ≤ 3*D+1 := by
        by_contra hx
        have m := Nat.mul_le_mul_right a (show 3*D+1+1 ≤ N by omega)
        rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_assoc] at m
        omega
      have t := Nat.mul_le_mul_right b (show 4≤j by omega)
      have t' := Nat.mul_le_mul_right (2*D+1) (show 4≤j by omega)
      omega
  exact ⟨change o hb ha ha hb idw (fun i j => (hh i j).mp),
    change o hb ha (by decide) (by omega) idw (fun i j => (hh i j).mpr)⟩

#print axioms mixed_levels
#print axioms profiles
#print axioms change
#print axioms original
#print axioms transfer
#print axioms equivalent

end PalletLoading.AxisChange
