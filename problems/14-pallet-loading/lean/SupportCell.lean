import SupportVertex
import SupportClosed

/-! Fix a supporting pair and the two integer levels bounding its
value on each axis. The allowed weak comparisons preserve these data
and the choice of diagonal. A strict failure on either triangle can
therefore be transferred to one bounded vertex. -/

namespace PalletLoading.Support.Vertex
open AxisChange Lines Finset

variable {W H a b k l m z w Z V M i j p r s q U D : ℕ}

private theorem flip (h : Preserves (W/b) (H/b) D z w m Z V M) :
    Preserves (H/b) (W/b) D w z m V Z M := by
  intro a b c d e f ha hb hc hd he hf order nz
  rw [add_comm (a*w),add_comm (d*w)] at nz
  rw [add_comm (a*V),add_comm (d*V)]
  exact h b a c e d f hb ha hc he hd hf (order.imp And.symm And.symm) nz

/-- The pair (i,j) supports the first wall and p,p+1 bound its
normalized value. We allow both boundaries. -/
private structure Piece (W a b m z i j p : ℕ) : Prop where
  fit : i*a+j*b≤W
  active : wall W a b m z=j*z+i*m
  low : p*m≤wall W a b m z
  high : wall W a b m z≤(p+1)*m

private theorem at_point (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (W z : ℕ) : ∃ i j p, Piece W a b m z i j p := by
  let S := (range (W+1) ×ˢ range (W+1)).filter (fun t : ℕ × ℕ => t.1*a+t.2*b≤W)
  have ne : S.Nonempty := ⟨(0,0),by simp [S]⟩
  obtain ⟨⟨i,j⟩,mem,e⟩ := exists_mem_eq_sup S ne (fun t => t.1*m+t.2*z)
  refine ⟨i,j,wall W a b m z/m,(mem_filter.mp mem).2,
    (wall_eq ha hb).trans (e.trans (add_comm _ _)),Nat.div_mul_le_self _ _,?_⟩
  exact ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le

private theorem Piece.bounds (h : Piece W a b m z i j p)
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (clip : z≤b*m) : i≤W ∧ j≤W/b ∧ p≤W := by
  have base := h.fit
  have iW : i+j*b≤W := (Nat.add_le_add_right (Nat.le_mul_of_pos_right i ha) _).trans base
  have jW : j≤W/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  refine ⟨by omega,jW,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ ≤ wall W a b m z := h.low
    _ = j*z+i*m := h.active
    _ ≤ j*(b*m)+i*m := Nat.add_le_add_right (Nat.mul_le_mul_left _ clip) _
    _ = (i+j*b)*m := by ring
    _ ≤ W*m := Nat.mul_le_mul_right _ iW

private theorem Piece.transfer (h : Piece W a b m z i j p)
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (clip : z≤b*m) (size : W+1≤D)
    (keep : Preserves (W/b) U D z w m Z V M) : Piece W a b M Z i j p := by
  obtain ⟨hi,hj,hp⟩ := h.bounds ha hb hm clip
  have support : FitsInto W a b (wall W a b m z) m z := (wall_le_iff ha hb).mp le_rfl
  have act : wall W a b M Z = j*Z+i*M := by
    apply le_antisymm
    · apply (wall_le_iff ha hb).mpr
      intro c d ok
      have cd : c≤W := by have := Nat.le_mul_of_pos_right c ha; omega
      have dd : d≤W/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      have ord : (d≤j ∧ 0≤(0:ℕ)) ∨ (j≤d ∧ 0≤(0:ℕ)) := by omega
      have f := keep d 0 c j 0 i dd (Nat.zero_le _) (by omega) hj (Nat.zero_le _) (by omega) ord
      simp only [zero_mul,add_zero] at f
      rw [add_comm]
      apply f
      rw [add_comm (d*z),← h.active]
      exact support _ _ ok
    · rw [add_comm (j*Z)]
      exact ((wall_le_iff ha hb).mp le_rfl) _ _ h.fit
  have lo := keep 0 0 p j 0 i (Nat.zero_le _) (Nat.zero_le _) (by omega)
    hj (Nat.zero_le _) (by omega) (Or.inl ⟨Nat.zero_le _,le_rfl⟩)
  have up := keep j 0 i 0 0 (p+1) hj (Nat.zero_le _) (by omega)
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (Or.inr ⟨Nat.zero_le _,le_rfl⟩)
  simp only [zero_mul,add_zero,zero_add] at lo up
  refine ⟨h.fit,act,?_,?_⟩
  · rw [act]
    exact lo (h.active ▸ h.low)
  · rw [act]
    exact up (h.active ▸ h.high)

private theorem line {x y t : ℕ} (P Q i j r s : ℕ) :
    Q*(j*x+i*t)+P*(s*y+r*t)=Q*j*x+P*s*y+(Q*i+P*r)*t := by ring

private theorem move (ha : 0<a) (hb : 0<b) (wide : b≤W) (tall : b≤H)
    (hm : 0<m) (hz : z≤b*m) (hw : w≤b*m)
    (x : Piece W a b m z i j p) (y : Piece H a b m w r s q)
    (P Q : ℕ)
    (bad : Q*wall W a b m z + P*wall H a b m w < k*z+l*w+P*Q*m) :
    ∃ Z V M : ℕ, 0<M ∧ M≤W/b*(H/b) ∧ Z≤b*M ∧ V≤b*M ∧
      Piece W a b M Z i j p ∧ Piece H a b M V r s q ∧
      (wall W a b m z+wall H a b m w≤(p+q+1)*m →
        wall W a b M Z+wall H a b M V≤(p+q+1)*M) ∧
      ((p+q+1)*m≤wall W a b m z+wall H a b m w →
        (p+q+1)*M≤wall W a b M Z+wall H a b M V) ∧
      Q*wall W a b M Z + P*wall H a b M V < k*Z+l*V+P*Q*M := by
  have u : 1≤W/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using wide)
  have v : 1≤H/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using tall)
  rw [x.active,y.active,line] at bad
  obtain ⟨Z,V,M,pos,bound,sz,sv,h,fail⟩ :=
    shrink (D:=W+H+1) u v hb (by omega) hm hz hw bad
  have nx := x.transfer ha hb hm hz (by omega : W+1≤W+H+1) h
  have ny := y.transfer ha hb hm hw (by omega : H+1≤W+H+1) (flip h)
  obtain ⟨hi,hj,hp⟩ := x.bounds ha hb hm hz
  obtain ⟨hr,hs,hq⟩ := y.bounds ha hb hm hw
  have lo := h j s (i+r) 0 0 (p+q+1) hj hs (by omega) (Nat.zero_le _) (Nat.zero_le _)
    (by omega) (Or.inr ⟨Nat.zero_le _,Nat.zero_le _⟩)
  have up := h 0 0 (p+q+1) j s (i+r) (Nat.zero_le _) (Nat.zero_le _) (by omega)
    hj hs (by omega) (Or.inl ⟨Nat.zero_le _,Nat.zero_le _⟩)
  simp only [zero_mul,zero_add,add_mul i] at lo up
  refine ⟨Z,V,M,pos,bound,sz,sv,nx,ny,?_,?_,?_⟩
  · rw [x.active,y.active,nx.active,ny.active]
    omega
  · rw [x.active,y.active,nx.active,ny.active]
    omega
  · rw [nx.active,ny.active,line]
    exact fail

/-- A failure on clipped ratios gives a failure whose denominator
is bounded by the product of the maximum counts of b on the walls.
One fixed orientation count pair is used throughout. -/
theorem reduce (ha : 0<a) (hb : 0<b) (wide : b≤W) (tall : b≤H)
    (hm : 0<m) (hz : z≤b*m) (hw : w≤b*m) (bad : ¬Pass W H a b k l m z w) :
    ∃ Z V M : ℕ, 0<M ∧ M≤W/b*(H/b) ∧ Z≤b*M ∧ V≤b*M ∧ ¬Pass W H a b k l M Z V := by
  obtain ⟨i,j,p,x⟩ := at_point ha hb hm W z
  obtain ⟨r,s,q,y⟩ := at_point ha hb hm H w
  rcases le_total (wall W a b m z+wall H a b m w) ((p+q+1)*m) with lo|up
  · have fail := (lower hm x.low x.high y.low y.high lo).mp bad
    obtain ⟨Z,V,M,pos,bound,sz,sv,nx,ny,h,_,g⟩ := move ha hb wide tall hm hz hw x y p q fail
    exact ⟨Z,V,M,pos,bound,sz,sv,(lower pos nx.low nx.high ny.low ny.high (h lo)).mpr g⟩
  · have fail := (upper hm x.low x.high y.low y.high up).mp bad
    obtain ⟨Z,V,M,pos,bound,sz,sv,nx,ny,_,h,g⟩ :=
      move ha hb wide tall hm hz hw x y (p+1) (q+1) fail
    exact ⟨Z,V,M,pos,bound,sz,sv,(upper pos nx.low nx.high ny.low ny.high (h up)).mpr g⟩

#print axioms reduce
end PalletLoading.Support.Vertex
