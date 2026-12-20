import Samples
import SignedEquality

/-! A column with a vacancy at a least frequent row residue cannot
contain the maximal number of long intervals. -/
namespace PalletLoading.Bands
open Finset Lines Samples Signed

variable {n a b W H K β α Q D F x y : ℕ} {Z : Fin n → Box}

theorem vacancy (g : Good Z W H a b) (hb : 0<b)
    (hole : (x,y) ∈ missing Z W H) (low : H%b ≤ y%b) :
    count Z x a < H/b := by
  let I := univ.filter (fun i : Fin n => x ∈ (Z i).xs ∧ (Z i).w=a)
  let R := fun i => res b (y%b) (Z i).ys
  have hy : y ∈ axis 0 H := (mem_product.mp (mem_sdiff.mp hole).1).2
  have ymem : y ∈ cols H b (y%b) := mem_filter.mpr ⟨hy,rfl⟩
  have sub : I.biUnion R ⊆ (cols H b (y%b)).erase y := by
    intro z hz
    obtain ⟨i,hi,f⟩ := mem_biUnion.mp hz
    have yi := (mem_filter.mp f).1
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨g.yL i yi,(mem_filter.mp f).2⟩⟩
    intro e
    subst z
    exact (mem_sdiff.mp hole).2 (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_product.mpr ⟨(mem_filter.mp hi).2.1,yi⟩⟩)
  have dis : (↑I : Set (Fin n)).PairwiseDisjoint R := by
    intro i hi j hj ij
    change Disjoint (R i) (R j)
    rw [disjoint_left]
    intro z zi zj
    exact disjoint_left.mp (g.sep i j ij)
      (mem_product.mpr ⟨(mem_filter.mp hi).2.1,(mem_filter.mp zi).1⟩ : (x,z) ∈ (Z i).cells)
      (mem_product.mpr ⟨(mem_filter.mp hj).2.1,(mem_filter.mp zj).1⟩)
  have one (i : Fin n) (hi : i ∈ I) : (R i).card=1 := by
    have w := (mem_filter.mp hi).2.2
    have z : (Z i).h=b := by have := g.dir i; omega
    dsimp only [R,Box.ys]
    rw [z,one_hit _ _ _ (Nat.mod_lt _ hb)]
  have e : count Z x a = I.card := by
    unfold count
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have sz : (cols H b (y%b)).card = H/b := by
    have s := residue_count (Nat.mod_lt y hb) H
    rw [if_neg (not_lt.mpr low)] at s
    unfold cols
    omega
  have h := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl one,sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem ymem,sz] at h
  have p := card_pos.mpr (show (cols H b (y%b)).Nonempty from ⟨y,ymem⟩)
  omega

theorem low_shadow (g : Good Z W H a b) (hb : 0<b)
    (eq : (missing Z W H).card=(b-W%b)*(b-H%b))
    (lt : (missing Z W H).card<W%b*(H%b)) :
    shadow b (missing Z W H) = lowerBlock W H b := by
  have le : (shadow b (missing Z W H)).card ≤ (missing Z W H).card := card_image_le
  rcases g.blocks (Or.inr rfl) hb with s|s
  · have c := (card_le_card s).trans le
    rw [upperBlock,card_product,axis_card,axis_card] at c
    omega
  · apply Eq.symm
    apply eq_of_subset_of_card_le s
    rw [lowerBlock,card_product,axis_card,axis_card]
    exact le.trans eq.le

theorem ceiling (g : Good Z W H a b) (ha : 0<a) (hab : a<b)
    (fill : Unique a b H α β) (quo : H/b=β+1)
    (loc : shadow b (missing Z W H)=lowerBlock W H b) :
    total Z a ≤ W/a*β := by
  have limit (u : ℕ) (hu : u ∈ axis 0 W) : count Z u a ≤ β := by
    by_cases c : ∀ v ∈ axis 0 H, (u,v) ∉ missing Z W H
    · have eq := (g.full hu c).symm.trans (g.by_width hab.ne u)
      exact (fill.2 _ _ eq).2.le
    push_neg at c
    obtain ⟨v,_,z⟩ := c
    have low : (u%b,v%b) ∈ shadow b (missing Z W H) := mem_image.mpr ⟨(u,v),z,rfl⟩
    rw [loc,lowerBlock,mem_product,axis_mem,axis_mem] at low
    have h := vacancy g (by omega) z low.2.1
    omega
  have p := Nat.mod_lt W ha
  rw [← g.count_total p]
  have sz : (res a (W%a) (axis 0 W)).card=W/a := by
    have s := residue_count p W
    rw [if_neg (by omega)] at s
    omega
  calc
    _ ≤ ∑ _u ∈ res a (W%a) (axis 0 W), β :=
      sum_le_sum fun u hu => limit u (mem_filter.mp hu).1
    _ = _ := by rw [sum_const,smul_eq_mul,sz]

/-- A necessary inequality when two long periods remain after the
vertical bands. The hypotheses are arithmetic on the original lengths. -/
theorem two_periods (pack : RealPacks W H a b n) (ha : 0<a) (hab : a<b)
    (fill : Unique a b H α β) (quo : H/b=β+1)
    (area : W*H=n*(a*b)+(b-W%b)*(b-H%b)) (lt : (b-W%b)*(b-H%b)<W%b*(H%b)) :
    β*(W%a) ≤ 2*(b-W%b) := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  have hb : 0<b := by omega
  have eq := g.waste area
  have loc := low_shadow g hb eq (eq.trans_lt lt)
  have lim := ceiling g ha hab fill quo loc
  have sw : Strict b W H (W/b+1) (H/b+1) ((b-W%b)*(b-H%b)) :=
    Or.inr ⟨rfl,rfl,rfl,lt⟩
  obtain ⟨⟨i,hi,ci,free⟩,_⟩ := full_of_strict g hb eq sw
  have X : total Z b=(W/b+1)*α := by
    rw [g.count_full hab.ne fill free (Or.inr rfl) hi,ci,if_pos rfl]
  have sum := g.tile_total hab.ne
  rw [X] at sum
  have w : (W/b+1)*b=W+(b-W%b) := by
    have e := Nat.div_add_mod W b
    rw [add_mul,one_mul,Nat.mul_comm (W/b)]
    have := Nat.mod_lt W hb
    omega
  have h : (β+2)*b=H+(b-H%b) := by
    have e := Nat.div_add_mod H b
    rw [quo,mul_add,mul_one] at e
    have := Nat.mod_lt H hb
    rw [add_mul,two_mul,Nat.mul_comm β]
    omega
  have F' : a*α+(b-H%b)=2*b := by
    have z := fill.1
    rw [add_mul,mul_comm β b] at h
    omega
  have Y : a*total Z a+2*(b-W%b)=β*W := by
    apply Nat.eq_of_mul_eq_mul_left hb
    linarith only [area,congrArg (fun z => z*(a*b)) sum,
      congrArg (fun z => z*(a*α)) w,congrArg (fun z => z*W) fill.1,
      congrArg (fun z => z*(b-W%b)) F']
  linarith only [Y,Nat.mul_le_mul_left a lim,
    congrArg (fun z => z*β) (Nat.div_add_mod W a)]

#print axioms vacancy
#print axioms two_periods
end PalletLoading.Bands
