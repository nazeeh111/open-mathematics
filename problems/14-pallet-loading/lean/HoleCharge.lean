import KernelWord

/-! The single-hole criterion from one-vacancy.md.
The color at the hole gives a product attaining its largest possible
absolute value. Both factors must attain the same signed extreme. -/

namespace PalletLoading.Hole
open Lines Grids Finset
abbrev Cell := ℕ × ℕ

variable {a b W H x y m L r : ℕ} {I : Type} [Fintype I] {Z : I → Box}
  {S : Finset Cell} {c : I → ℝ}

def mask (W H x y : ℕ) := (board W H).cells.erase (x,y)

theorem in_mask {i j : ℕ} :
    (i,j)∈mask W H x y ↔ (i≠x ∨ j≠y) ∧ i<W ∧ j<H := by
  simp [mask,board,Box.cells,Box.xs,Box.ys,axis_mem,Prod.ext_iff,not_and_or]
  tauto

theorem mask_size (hx : x<W) (hy : y<H) :
    (mask W H x y).card=W*H-1 := by
  have hit : (x,y)∈(board W H).cells := by
    simp [board,Box.cells,Box.xs,Box.ys,axis_mem,hx,hy]
  rw [mask,card_erase_of_mem hit,Box.size]
  rfl

def load (Z : I → Box) (c : I → ℝ) (z : Cell) :=
  ∑ i, if z∈(Z i).cells then c i else 0

/-- A finite nonnegative real weighting of integral tiles contained in S.
Each cell has total load one. The indexing type may have repetitions. -/
structure Exact (a b : ℕ) (S : Finset Cell) (Z : I → Box) (c : I → ℝ) : Prop where
  shape : ∀ i, Waste.Word.Shape a b (Z i)
  inside : ∀ i, (Z i).cells⊆S
  nonneg : ∀ i, 0≤c i
  full : ∀ z∈S, load Z c z=1

def Fractional (a b : ℕ) (S : Finset Cell) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Z : I → Box) (c : I → ℝ), Exact a b S Z c

theorem Exact.balance (h : Exact a b S Z c) (f : Cell → ℤ)
    (zero : ∀ i, ∑ z∈(Z i).cells, f z=0) : ∑ z∈S, f z=0 := by
  have real : ∑ z∈S, (f z : ℝ)=0 := by
    calc
      _ = ∑ z∈S, load Z c z * (f z : ℝ) :=
        sum_congr rfl fun z hz => by rw [h.full z hz,one_mul]
      _ = 0 := by
        simp only [load,sum_mul,ite_mul,zero_mul]
        rw [sum_comm]
        refine sum_eq_zero fun i _ => ?_
        have e : S.filter (fun z => z∈(Z i).cells)=(Z i).cells := by
          ext z
          exact mem_filter.trans (and_iff_right_of_imp (fun hz => h.inside i hz))
        rw [← sum_filter,e,← mul_sum]
        have v : ∑ z∈(Z i).cells, (f z : ℝ)=0 := by exact_mod_cast zero i
        rw [v,mul_zero]
  exact_mod_cast real

def delta (m r L : ℕ) : ℤ := L-(m:ℤ)*(res m r (axis 0 L)).card

private theorem deviation (hm : 1<m) (hr : r<m) :
    1-(m:ℤ)≤delta m r L ∧ delta m r L≤m-1 ∧
    (delta m r L=1-m → L%m=1 ∧ r=0) ∧
    (delta m r L=(m:ℤ)-1 → L%m+1=m ∧ r+1=m) := by
  have rem := Nat.mod_lt L (show 0<m by omega)
  have div : (m:ℤ)*(L/m:ℕ)+(L%m:ℕ)=L := by exact_mod_cast Nat.div_add_mod L m
  unfold delta
  rw [residue_count hr,mul_add]
  split <;> simp only [mul_zero,mul_one] <;> omega

private theorem extreme {u v d : ℤ} (pos : 0<d)
    (lo : -d≤u) (hi : u≤d) (low : -d≤v) (high : v≤d)
    (eq : u*v=d*d) : (u= -d ∧ v= -d) ∨ (u=d ∧ v=d) := by
  rcases le_total u 0 with neg|nonneg
  · left
    have one := mul_le_mul_of_nonpos_left low neg
    have two := mul_le_mul_of_nonpos_right lo (neg_nonpos.mpr pos.le)
    have gu : u= -d := by nlinarith
    subst u
    exact ⟨rfl,by nlinarith⟩
  · right
    have one := mul_le_mul_of_nonneg_left high nonneg
    have two := mul_le_mul_of_nonneg_right hi pos.le
    have gu : u=d := by nlinarith
    subst u
    exact ⟨rfl,by nlinarith⟩

/-- For this modulus, either each board remainder is one and the hole
is in class zero, or all four residues are the last class. -/
def Sign (m W H x y : ℕ) :=
  (W%m=1 ∧ H%m=1 ∧ x%m=0 ∧ y%m=0) ∨
  (W%m+1=m ∧ H%m+1=m ∧ x%m+1=m ∧ y%m+1=m)

theorem Exact.sign (h : Exact a b (mask W H x y) Z c) (hx : x<W) (hy : y<H)
    (hm : 1<m) (side : m=a ∨ m=b) : Sign m W H x y := by
  have xm := Nat.mod_lt x (show 0<m by omega)
  have ym := Nat.mod_lt y (show 0<m by omega)
  have hit : (x,y)∈(board W H).cells := by
    simp [board,Box.cells,Box.xs,Box.ys,axis_mem,hx,hy]
  have z := h.balance (charge m (x%m) (y%m)) (fun i =>
    zero_charge _ _ _ xm ym (Z i) (by
      have hi := h.shape i
      unfold Waste.Word.Shape at hi
      omega))
  have eq := add_sum_erase (board W H).cells (charge m (x%m) (y%m)) hit
  rw [← show mask W H x y=(board W H).cells.erase (x,y) from rfl,z,add_zero,box_charge] at eq
  have product : delta m (x%m) W * delta m (y%m) H = ((m:ℤ)-1)*((m:ℤ)-1) := by
    change charge m (x%m) (y%m) (x,y)=delta m (x%m) W * delta m (y%m) H at eq
    rw [← eq]
    simp only [charge,mark,if_true]
    ring
  obtain ⟨l,u,d,e⟩ := deviation (L:=W) hm xm
  obtain ⟨k,v,f,g⟩ := deviation (L:=H) hm ym
  rcases extreme (by omega : 0<(m:ℤ)-1) (by omega) u (by omega) v product with ⟨p,q⟩|⟨p,q⟩
  · have i := d (by omega)
    have j := f (by omega)
    exact Or.inl ⟨i.1,j.1,i.2,j.2⟩
  · exact Or.inr ⟨(e p).1,(g q).1,(e p).2,(g q).2⟩

#print axioms Exact.balance
#print axioms Exact.sign
end PalletLoading.Hole
