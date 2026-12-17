import Samples

/-! Color counts of the vacant cells and the two column exclusions. -/
namespace PalletLoading.Samples
open Finset Lines Grids

variable {n W H b i K N : ℕ} {Z : Fin n → Box}

def color (Z : Fin n → Box) (W H i : ℕ) :=
  (missing Z W H).filter (fun z => z.1%3=i)

private theorem col_ink (q : Box) (i : ℕ) :
    (∑ z ∈ q.cells,ink 3 i z.1) = ((res 3 i q.xs).card : ℤ)*q.h := by
  unfold Box.cells
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,Box.ys,axis_card,← mul_sum,ink_count,mul_comm]

theorem colors (g : Good Z W H 3 b) (hb : 3<b) (hi : i<3) :
    ∃ M : ℕ, (color Z W H i).card + b*total Z 3 + 3*M = (cols W 3 i).card*H := by
  let f (k : Fin n) := if (Z k).w=b then (res 3 i (Z k).xs).card else 0
  refine ⟨∑ k, f k,?_⟩
  have cov : (∑ z ∈ cover Z,ink 3 i z.1) =
      ((b*total Z 3+3*∑ k, f k : ℕ):ℤ) := by
    unfold cover total
    rw [sum_biUnion (by intro k _ l _ h; exact g.sep k l h)]
    rw [mul_sum,mul_sum,← sum_add_distrib,Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [col_ink]
    have ne : 3≠b := hb.ne
    rcases g.dir k with ⟨u,v⟩|⟨u,v⟩ <;>
      simp [f,Box.xs,u,v,ne,ne.symm,one_hit _ _ i hi,mul_comm]
  have e := sum_sdiff g.sub (f:=fun z => ink 3 i z.1)
  rw [cov,col_ink] at e
  have inc : (∑ z ∈ missing Z W H, ink 3 i z.1) = ((color Z W H i).card : ℤ) := by
    simp [color,ink,← sum_filter]
  change (∑ z ∈ missing Z W H, ink 3 i z.1) + _ = ((cols W 3 i).card : ℤ)*H at e
  rw [inc] at e
  rw [add_assoc]
  exact_mod_cast e

private theorem two_colors (Z : Fin n → Box) (W H : ℕ) :
    (color Z W H 1).card + (color Z W H 2).card ≤ (missing Z W H).card := by
  have h : Disjoint (color Z W H 1) (color Z W H 2) := by
    rw [disjoint_left]
    intro z one two
    have := (mem_filter.mp one).2
    have := (mem_filter.mp two).2
    omega
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

private theorem uniqueH (hr : b%3≠0)
    (e : H = 3*N+b*2) (bound : H<5*b) : Unique 3 b H N 2 := by
  refine ⟨e,?_⟩
  intro u v t
  have v4 : v ≤ 4 := by
    by_contra! over
    have := Nat.mul_le_mul_left b (show 5 ≤ v by omega)
    omega
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  have bt : b%3=1 ∨ b%3=2 := by omega
  rcases cases with h₀|h₀|h₀|h₀|h₀ <;> subst v <;> rcases bt with e₁|e₂ <;> omega

private theorem onlyHigh (g : Good Z W H 3 b) (hb : 3<b)
    (area : W*H=n*(3*b)+K) (size : K=W%b*(H%b))
    (small : K<(b-W%b)*(b-H%b)) :
    shadow b (missing Z W H) = upperBlock W H b := by
  have le : (shadow b (missing Z W H)).card ≤ K := (g.waste area) ▸ card_image_le
  rcases g.blocks (Or.inr rfl) (show 0<b by omega) with sub|sub
  · apply Eq.symm
    apply eq_of_subset_of_card_le sub
    rw [upperBlock,card_product,axis_card,axis_card]
    exact le.trans size.le
  · have z := (card_le_card sub).trans le
    rw [lowerBlock,card_product,axis_card,axis_card] at z
    omega

private theorem onlyLow (g : Good Z W H 3 b) (hb : 3<b)
    (area : W*H=n*(3*b)+K) (size : K=(b-W%b)*(b-H%b))
    (small : K<W%b*(H%b)) :
    shadow b (missing Z W H) = lowerBlock W H b := by
  have le : (shadow b (missing Z W H)).card ≤ K := (g.waste area) ▸ card_image_le
  rcases g.blocks (Or.inr rfl) (show 0<b by omega) with sub|sub
  · have z := (card_le_card sub).trans le
    rw [upperBlock,card_product,axis_card,axis_card] at z
    omega
  · apply Eq.symm
    apply eq_of_subset_of_card_le sub
    rw [lowerBlock,card_product,axis_card,axis_card]
    exact le.trans size.le

/-- The top count with first remainder one and second remainder 3 - b%3. -/
theorem thin_high (pack : RealPacks W H 3 b n) (hb : 3<b) (hr : b%3≠0)
    (w : W%b=1) (q3 : W/b%3=0) (h : H/b=3) (t : H%b=3-b%3)
    (area : W*H=n*(3*b)+H%b) : False := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  let q := W/b
  let m := W/3
  let N := (H-b*2)/3
  have wq : W=b*q+1 := by
    have := Nat.div_add_mod W b
    dsimp [q]
    omega
  have ht : H=3*b+H%b := by
    have e := Nat.div_add_mod H b
    rw [h] at e
    omega
  have hv : H=3*N+b*2 := by dsimp [N]; omega
  have uq := uniqueH hr hv (show H<5*b by omega)
  have small : H%b<(b-W%b)*(b-H%b) := by
    have u : 3*2≤(b-W%b)*(b-H%b) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have loc := onlyHigh g hb area (by rw [w,one_mul]) small
  have free : Misses Prod.fst (missing Z W H) b 1 := by
    intro z hz hz1
    have mem : (z.1%b,z.2%b) ∈ shadow b (missing Z W H) := mem_image.mpr ⟨z,hz,rfl⟩
    rw [loc,upperBlock,mem_product,axis_mem] at mem
    omega
  have cnt := g.count_full hb.ne uq free (Or.inr rfl) (show 1<b by omega)
  have cq := residue_count (show 1<b by omega) W
  rw [if_pos rfl] at cnt
  rw [if_neg (by omega : ¬1<W%b)] at cq
  have X : total Z b = q*N := by
    rw [cnt,show (res b 1 (axis 0 W)).card=q by dsimp [q]; omega]
  have div3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero q3
  have wd : W=3*m+1 := by
    obtain ⟨v,e⟩ := div3
    have we : W=3*(b*v)+1 := by rw [wq,e]; ring
    dsimp [m]
    omega
  have Y : total Z 3=2*m+1 := by
    have e : W*H=(q*N+(2*m+1))*(3*b)+H%b := by
      calc
        _ = (b*q)*(3*N)+W*(b*2)+(H-b*2) := by rw [wq,hv,Nat.add_sub_cancel]; ring
        _ = _ := by
          have h3 : H-b*2=b+H%b := by omega
          rw [h3,wd]
          ring
    have count := Nat.eq_of_mul_eq_mul_right (show 0<3*b by omega)
      (show n*(3*b)=(q*N+(2*m+1))*(3*b) by omega)
    have sum := g.tile_total hb.ne
    omega
  have costly (i : ℕ) (l : 1≤i) (lt : i<3) : H%b ≤ (color Z W H i).card := by
    obtain ⟨k,z⟩ := colors g hb lt
    have size : (cols W 3 i).card=m := by
      have e := residue_count lt W
      rw [if_neg (by omega : ¬i<W%3)] at e
      unfold cols
      dsimp [m]
      omega
    have v : (color Z W H i).card+b+3*k=3*(N*m) := by
      rw [size,Y] at z
      rw [mul_add,mul_one] at z
      have f : m*H=3*(N*m)+b*(2*m) := by rw [hv]; ring
      omega
    omega
  have one := costly 1 (by decide) (by decide)
  have two := costly 2 (by decide) (by decide)
  have le := two_colors Z W H
  rw [g.waste area] at le
  omega

/-- A gap cannot isolate a filled segment of length b-1 at either end
of its row when b is two modulo three. -/
private theorem blocked_edge (g : Good Z W H 3 b) (hb : 3<b) (hr : b%3=2)
    (loc : ∀ z ∈ missing Z W H, z.1%b=b-1)
    {x y : ℕ} (gap : (x,y) ∈ missing Z W H)
    (edge : x=b-1 ∨ x+b=W) : False := by
  classical
  let lo := if x=b-1 then 0 else x+1
  let seg := axis lo (b-1)
  have bx : x%b=b-1 := loc _ gap
  have atB := (mem_sdiff.mp gap).1
  have xx : x ∈ axis 0 W := (mem_product.mp atB).1
  have yy : y ∈ axis 0 H := (mem_product.mp atB).2
  rw [axis_mem] at xx
  have position : (lo=0 ∧ x=b-1) ∨ (lo=x+1 ∧ x+b=W) := by
    dsimp only [lo]
    split <;> omega
  have out (k : Fin n) (yk : y ∈ (Z k).ys) : x ∉ (Z k).xs := by
    intro xk
    exact (mem_sdiff.mp gap).2 (mem_biUnion.mpr ⟨k,mem_univ _,mem_product.mpr ⟨xk,yk⟩⟩)
  let I := univ.filter (fun k : Fin n => y ∈ (Z k).ys ∧ ∃ v ∈ seg, v ∈ (Z k).xs)
  have sub (k) (hk : k ∈ I) : (Z k).xs ⊆ seg := by
    obtain ⟨yk,v,hv,vk⟩ := (mem_filter.mp hk).2
    have xk := out k yk
    intro z hz
    have wall := g.xL k hz
    simp only [Box.xs,seg,axis_mem] at xk hv vk wall hz ⊢
    omega
  have dis : (↑I : Set (Fin n)).PairwiseDisjoint (fun k => (Z k).xs) := by
    intro k hk l hl ne
    change Disjoint (Z k).xs (Z l).xs
    rw [disjoint_left]
    intro z zk zl
    exact disjoint_left.mp (g.sep k l ne)
      (mem_product.mpr ⟨zk,(mem_filter.mp hk).2.1⟩ : (z,y) ∈ (Z k).cells)
      (mem_product.mpr ⟨zl,(mem_filter.mp hl).2.1⟩)
  have eq : I.biUnion (fun k => (Z k).xs) = seg := by
    ext z
    constructor
    · intro mem
      obtain ⟨k,hk,h⟩ := mem_biUnion.mp mem
      exact sub k hk h
    intro hz
    have h := axis_mem.mp hz
    have wall : z ∈ axis 0 W := axis_mem.mpr (by omega)
    have zr : z%b≠b-1 := by
      by_cases hx : x=b-1
      · have hlo : lo=0 := by simp [lo,hx]
        rw [Nat.mod_eq_of_lt (show z<b by omega)]
        omega
      have phi : x+1=b*(x/b+1) := by
        have := Nat.div_add_mod x b
        rw [Nat.mul_add,mul_one]
        omega
      have lt : z-(x+1)<b-1 := by omega
      conv_lhs =>
        arg 1
        rw [show z=z-(x+1)+b*(x/b+1) by omega]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      exact lt.ne
    have occ : (z,y) ∈ cover Z := by
      apply Classical.byContradiction
      intro hn
      exact zr (loc (z,y) (mem_sdiff.mpr ⟨mem_product.mpr ⟨wall,yy⟩,hn⟩))
    obtain ⟨k,_,h⟩ := mem_biUnion.mp occ
    have xy := mem_product.mp h
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,xy.2,z,hz,xy.1⟩,xy.1⟩
  have widths (k) (hk : k ∈ I) : (Z k).xs.card=3 := by
    have h := card_le_card (sub k hk)
    simp only [seg,Box.xs,axis_card] at h ⊢
    have := g.dir k
    omega
  have sizes := congrArg Finset.card eq
  rw [card_biUnion dis,sum_congr rfl widths,sum_const,smul_eq_mul] at sizes
  simp only [seg,axis_card] at sizes
  omega

/-- The complementary block obstruction with one final column class. -/
theorem thin_low (pack : RealPacks W H 3 b n) (hb : 3<b) (hr : b%3=2)
    (w : W%b=b-1) (wd : W%3=0) (h : H/b=4) (ht : H%3=(2*b)%3)
    (size : K=b-H%b) (casesW : W/b=4 ∨ K=3)
    (area : W*H=n*(3*b)+K) : False := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  let Q := W/b+1
  let m := W/3
  let N := (H-b*2)/3
  have wq : W+1=b*Q := by
    have := Nat.div_add_mod W b
    unfold Q
    rw [mul_add,mul_one]
    omega
  have hw : W=3*m := by dsimp [m]; omega
  have hh : H=4*b+H%b := by
    have e := Nat.div_add_mod H b
    rw [h] at e
    omega
  have hrem := Nat.mod_lt H (show 0<b by omega)
  have hK : H+K=5*b := by omega
  have hv : H=3*N+b*2 := by dsimp [N]; omega
  have uq := uniqueH (by omega : b%3≠0) hv (show H<5*b by omega)
  have sm : K<W%b*(H%b) := by
    have := Nat.mul_le_mul (show b-1≤W%b by omega) (show 1≤H%b by omega)
    rw [mul_one] at this
    omega
  have loc := onlyLow g hb area (by rw [w,show b-(b-1)=1 by omega,one_mul,size]) sm
  have abs : ∀ z ∈ missing Z W H, z.1%b=b-1 := by
    intro z hz
    have mem : (z.1%b,z.2%b) ∈ shadow b (missing Z W H) := mem_image.mpr ⟨z,hz,rfl⟩
    rw [loc,lowerBlock,mem_product,axis_mem] at mem
    omega
  have free : Misses Prod.fst (missing Z W H) b 0 := by
    intro z hz
    have := abs z hz
    omega
  have cnt := g.count_full hb.ne uq free (Or.inr rfl) (show 0<b by omega)
  have cq := residue_count (show 0<b by omega) W
  rw [if_pos rfl] at cnt
  rw [if_pos (by omega : 0<W%b)] at cq
  have X : total Z b = Q*N := by
    rw [cnt,show (res b 0 (axis 0 W)).card=Q by dsimp [Q]; omega]
  have Y : total Z 3+1=2*m := by
    have e : (Q*N+2*m)*(3*b)+K = W*H+3*b := by
      calc
        _ = b*Q*(3*N)+3*m*(b*2)+K := by ring
        _ = (W+1)*(3*N)+W*(b*2)+K := by rw [← wq,← hw]
        _ = W*H+3*b := by
          have ez : 3*N+K=3*b := by omega
          rw [hv,← ez]
          ring
    have ct := Nat.eq_of_mul_eq_mul_right (show 0<3*b by omega)
      (show (n+1)*(3*b)=(Q*N+2*m)*(3*b) by rw [add_mul,one_mul]; omega)
    have := g.tile_total hb.ne
    omega
  have costly (i : ℕ) (lt : i<3) : 2 ≤ (color Z W H i).card := by
    obtain ⟨k,z⟩ := colors g hb lt
    have ci : (cols W 3 i).card=m := by
      have r := residue_count lt W
      rw [if_neg (by omega : ¬i<W%3)] at r
      unfold cols
      dsimp [m]
      omega
    rw [ci] at z
    have v : m*H = b*total Z 3+b+3*(m*N) := by
      calc
        _ = b*(2*m)+3*(m*N) := by rw [hv]; ring
        _ = _ := by rw [← Y]; ring
    have d : (color Z W H i).card+3*k=b+3*(m*N) := by omega
    omega
  have one := costly 1 (by decide)
  have two := costly 2 (by decide)
  have le := two_colors Z W H
  rw [g.waste area] at le
  have q4 : W/b=4 := by omega
  obtain ⟨⟨x,y⟩,mem⟩ := card_pos.mp (show 0<(color Z W H 1).card by omega)
  obtain ⟨gap,r⟩ := mem_filter.mp mem
  change x%3=1 at r
  have xb : x%b=b-1 := abs (x,y) gap
  have xl : x ∈ axis 0 W := (mem_product.mp (mem_sdiff.mp gap).1).1
  rw [axis_mem] at xl
  have xq : x/b<4 := by
    have vw : W=5*b-1 := by dsimp [Q] at wq; rw [q4] at wq; omega
    by_contra! no
    have := Nat.mul_le_mul_left b no
    have := Nat.div_add_mod x b
    omega
  apply blocked_edge g hb hr abs gap
  have e := Nat.div_add_mod x b
  unfold Q at wq
  rw [q4] at wq
  have split : ∀ d : ℕ, d<4 → d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  have list := split _ xq
  rcases list with u|u|u|u <;> rw [u] at e <;> omega

#print axioms thin_low

#print axioms colors
#print axioms thin_high
end PalletLoading.Samples
