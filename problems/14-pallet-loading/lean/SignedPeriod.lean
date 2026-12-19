import SignedBoxes

/-! Remove or expand an entire residue sample on each axis.
The area of the gaps is unchanged in the contraction and expansion. -/
namespace PalletLoading.Signed
open Finset Lines Grids

variable {a b c W H L M K Q S n m r t i j : ℕ} {Z : Fin n → Box}

def markCut (b i : ℕ) (d : ℤ) (x : ℕ) : ℤ :=
  x + d*(res b i (axis 0 x)).card

theorem markChange (b i : ℕ) (d : ℤ) (x w : ℕ) :
    change (markCut b i d) x w = w + d*(res b i (axis x w)).card := by
  have e : axis 0 (x+w) = axis 0 x ∪ axis x w := by
    ext
    simp only [axis_mem,mem_union]
    omega
  have dis : Disjoint (res b i (axis 0 x)) (res b i (axis x w)) := by
    rw [disjoint_left]
    intro z a h
    simp only [res,mem_filter,axis_mem] at a h
    omega
  have u : res b i (axis 0 (x+w)) = res b i (axis 0 x) ∪ res b i (axis x w) := by
    rw [e]
    exact filter_union _ _ _
  rw [change,markCut,markCut,u,card_union_of_disjoint dis]
  push_cast
  ring

theorem unmarked {x : ℕ} (h : x%b≠i) (d : ℤ) :
    jump (markCut b i d) x = 1 := by
  have eq : res b i (axis x 1) = ∅ := by
    ext y
    constructor
    · intro hy
      obtain ⟨l,t⟩ := mem_filter.mp hy
      have u := axis_mem.mp l
      exact False.elim (h (by rwa [show x=y by omega]))
    · simp
  change change (markCut b i d) x 1 = 1
  rw [markChange,eq]
  simp

theorem safe_down (ha : a≤b) (hi : i<b) :
    Safe a b (b-a) (markCut b i (-(a:ℤ))) := by
  refine ⟨by simp [markCut,axis,res],?_,?_⟩
  · intro x
    rw [markChange,one_hit x b i hi]
    omega
  · intro x
    have h : (res b i (axis x a)).card ≤ 1 := by
      rw [← one_hit x b i hi]
      refine card_le_card ?_
      intro z hz
      simp only [res,mem_filter,axis_mem] at hz ⊢
      omega
    rw [markChange]
    rcases (show (res b i (axis x a)).card=0 ∨ (res b i (axis x a)).card=1 by omega)
        with e|e <;> simp [e]

theorem safe_up (a : ℕ) (hi : i<b) :
    Safe a b (b+a) (markCut b i a) := by
  refine ⟨by simp [markCut,axis,res],?_,?_⟩
  · intro x
    rw [markChange,one_hit x b i hi]
    simp
  · intro x
    rw [markChange]
    let k := (res b i (axis x a)).card
    have e : (a:ℤ)+a*((res b i (axis x a)).card:ℤ) = ((a*(1+k):ℕ):ℤ) := by
      simp [k,mul_add]
    rw [e,Int.toNat_natCast]
    exact ⟨by omega,dvd_mul_right _ _⟩

/-- The specified numbers of full columns and rows occur in the two samples. -/
def Full (Z : Fin n → Box) (W H b Q S : ℕ) : Prop :=
  (∃ i<b, (res b i (axis 0 W)).card=Q ∧ Misses Prod.fst (missing Z W H) b i) ∧
  (∃ j<b, (res b j (axis 0 H)).card=S ∧ Misses Prod.snd (missing Z W H) b j)

theorem transfer (ok : Good Z W H a b) (clean : Full Z W H b Q S)
    (cost : (missing Z W H).card=K)
    {d : ℤ} (safe : ∀ i<b, Safe a b c (markCut b i d))
    (width : (L:ℤ)=W+d*Q) (height : (M:ℤ)=H+d*S)
    (tiles : L*M=m*(a*c)+K) (ha : 0<a) (hc : 0<c) :
    RealPacks L M a c m := by
  obtain ⟨⟨i,hi,qi,xi⟩,⟨j,hj,sj,yj⟩⟩ := clean
  have u : markCut b i d W=L := by rw [markCut,qi,width]
  have v : markCut b j d H=M := by rw [markCut,sj,height]
  have q := certificate ok (safe i hi) (safe j hj) u v
    (fun z hz => ⟨unmarked (xi z hz) d,unmarked (yj z hz) d⟩)
  rw [cost,tiles,Nat.add_sub_cancel] at q
  exact q.sound ha hc

#print axioms transfer
end PalletLoading.Signed
