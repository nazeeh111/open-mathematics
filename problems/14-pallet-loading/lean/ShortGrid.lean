import LineBalance

/-! The sharp short-side grid count. A sampled column meets at most H/a
tiles. At equality on the board all sampled columns must be full in count. -/
namespace PalletLoading.Lines
open Finset

variable {n W H a b : ℕ} {Z : Fin n → Box}

def sample (W a : ℕ) := res a (a-1) (axis 0 W)

theorem sample_card (W : ℕ) (ha : 0<a) : (sample W a).card = W/a := by
  have eq : sample W a = (range (W/a)).image (fun i => a*i+(a-1)) := by
    ext z
    simp only [sample, res, mem_filter, axis_mem, mem_image, mem_range]
    constructor
    · rintro ⟨⟨_,hz⟩,h⟩
      have hm := Nat.mod_add_div z a
      refine ⟨z/a, ?_, by omega⟩
      rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le ha, Nat.add_mul, Nat.one_mul, Nat.mul_comm (z/a)]
      omega
    · rintro ⟨i,hi,rfl⟩
      rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le ha, Nat.add_mul, Nat.one_mul, Nat.mul_comm i] at hi
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (show a-1<a by omega)]
      omega
  rw [eq,card_image_of_injective,card_range]
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h)

theorem Good.active_height (g : Good Z W H a b) (x : ℕ) :
    ∑ i ∈ active Z x, (Z i).h ≤ H := by
  have dis : (↑(active Z x) : Set (Fin n)).PairwiseDisjoint (fun i => (Z i).ys) := by
    intro i hi j hj ne
    change Disjoint (Z i).ys (Z j).ys
    rw [disjoint_left]
    intro y yi yj
    exact disjoint_left.mp (g.sep i j ne)
      (mem_product.mpr ⟨(mem_filter.mp hi).2, yi⟩ : (x,y) ∈ (Z i).cells)
      (mem_product.mpr ⟨(mem_filter.mp hj).2,yj⟩)
  have sub : (active Z x).biUnion (fun i => (Z i).ys) ⊆ axis 0 H := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact g.yL i hi
  have cards := card_le_card sub
  rw [card_biUnion dis,axis_card] at cards
  simpa only [Box.ys,axis_card] using cards

theorem Good.horizontal_meets (g : Good Z W H a b) (ha : 0<a) (hab : a<b) :
    total Z b ≤ ∑ x ∈ sample W a, count Z x b := by
  unfold total count
  rw [sum_comm]
  refine sum_le_sum ?_
  intro i _
  by_cases hw : (Z i).w=b
  · simp only [hw, and_true, if_true]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [← one_hit (Z i).x a (a-1) (by omega)]
    apply card_le_card
    intro x hx
    have le : x ∈ (Z i).xs := by
      have := axis_mem.mp (mem_filter.mp hx).1
      exact axis_mem.mpr (by omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨g.xL i le,(mem_filter.mp hx).2⟩,le⟩
  · simp [hw]

theorem Good.col_quota (g : Good Z W H a b) (ha : 0<a) (hab : a<b) (x : ℕ) :
    count Z x b + count Z x a ≤ H/a ∧
      (count Z x b + count Z x a = H/a → count Z x a ≤ H%a/(b-a)) := by
  have h := g.active_height x
  rw [g.by_width hab.ne] at h
  have e : a*count Z x b+b*count Z x a =
      (count Z x b+count Z x a)*a + count Z x a*(b-a) := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.mul_comm a, Nat.mul_comm b]
    have hh := Nat.mul_le_mul_left (count Z x a) hab.le
    omega
  rw [e] at h
  constructor
  · rw [Nat.le_div_iff_mul_le ha]
    omega
  intro eq
  rw [eq] at h
  rw [Nat.le_div_iff_mul_le (by omega : 0<b-a)]
  have := Nat.div_add_mod H a
  rw [Nat.mul_comm (H/a)] at h
  omega

theorem Good.short_axis (g : Good Z W H a b) (ha : 0<a) (hab : a<b) :
    n ≤ W/a*(H/a) ∧ (n = W/a*(H/a) → total Z a ≤ W/a*(H%a/(b-a))) := by
  have first := g.horizontal_meets ha hab
  have second : ∑ x ∈ sample W a, count Z x a = total Z a :=
    g.count_total (by omega : a-1<a)
  have ht := g.tile_total hab.ne
  let f (x : ℕ) := count Z x b+count Z x a
  have lo : n ≤ ∑ x ∈ sample W a, f x := by
    dsimp [f]
    rw [sum_add_distrib,second]
    omega
  have up (x : ℕ) (_ : x ∈ sample W a) : f x ≤ H/a := (g.col_quota ha hab x).1
  have hi := sum_le_sum up
  have all : ∑ _x ∈ sample W a, H/a = W/a*(H/a) := by
    rw [sum_const,smul_eq_mul,sample_card W ha]
  constructor
  · exact lo.trans (hi.trans_eq all)
  intro eq
  have same := (sum_eq_sum_iff_of_le up).mp (show
      ∑ x ∈ sample W a, f x = ∑ _x ∈ sample W a, H/a from by omega)
  rw [← second]
  calc
    _ ≤ ∑ _x ∈ sample W a, H%a/(b-a) :=
      sum_le_sum fun x hx => (g.col_quota ha hab x).2 (same x hx)
    _ = _ := by rw [sum_const,smul_eq_mul,sample_card W ha]

theorem short_axis_bound (ha : 0<a) (hab : a<b) (pack : RealPacks W H a b n) :
    n ≤ W/a*(H/a) ∧ (n = W/a*(H/a) →
      n ≤ H/a*(W%a/(b-a)) + W/a*(H%a/(b-a))) := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  obtain ⟨le,hs⟩ := g.short_axis ha hab
  refine ⟨le, fun hn => ?_⟩
  have h₁ := hs hn
  have h₂ := (g.flip.short_axis ha hab).2 (hn.trans (Nat.mul_comm _ _))
  have flip : total (fun i => (Z i).flip) a = total Z b := by
    unfold total
    apply sum_congr rfl
    intro i _
    have := g.dir i
    dsimp [Box.flip]
    split <;> split <;> omega
  rw [flip] at h₂
  rw [← g.tile_total hab.ne]
  exact Nat.add_le_add h₂ h₁

end PalletLoading.Lines
