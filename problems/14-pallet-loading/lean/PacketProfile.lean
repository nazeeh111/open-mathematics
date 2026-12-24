import PacketOrder
import Mathlib.Tactic.NormNum

/-! Column histories for the family of tiles of sides 11 and 11*d+4. -/
namespace PalletLoading.PacketProfile
open Finset Lines Phases
variable {n W H b d x i j q m : ℕ} {Z : Fin n → Box}

def sample (b i x : ℕ) := res b i (axis 0 x)
def blanks (Z : Fin n → Box) (W H b i x : ℕ) : ℤ :=
  ∑ y ∈ sample b i x, (holes (missing Z W H) y:ℤ)
def deficit (Z : Fin n → Box) (b i x : ℕ) : ℤ :=
  ∑ y ∈ sample b i x, (5-(count Z y 11:ℤ))
def starts (Z : Fin n → Box) (b x : ℕ) : ℤ :=
  ∑ k, if (Z k).w=b ∧ (Z k).x < x then (1:ℤ) else 0

theorem mem_sample (b i x y : ℕ) : y ∈ sample b i x ↔ y < x ∧ y%b=i := by
  simp [sample,res,axis_mem]

theorem at_zero (Z : Fin n → Box) (W H b i : ℕ) :
    blanks Z W H b i 0=0 ∧ deficit Z b i 0=0 := by
  have h : sample b i 0=∅ := by ext; simp [mem_sample]
  simp [blanks,deficit,h]

theorem advance (Z : Fin n → Box) (W H b i x : ℕ) :
    blanks Z W H b i (x+1)=blanks Z W H b i x+
      (if x%b=i then (holes (missing Z W H) x:ℤ) else 0) ∧
    deficit Z b i (x+1)=deficit Z b i x+
      (if x%b=i then 5-(count Z x 11:ℤ) else 0) := by
  by_cases e : x%b=i
  · have h : sample b i (x+1) = insert x (sample b i x) := by
      ext y
      simp only [mem_sample,mem_insert]
      by_cases t : y=x
      · simp [t,e]
      · omega
    have m : x ∉ sample b i x := by simp [mem_sample]
    simp only [blanks,deficit,h,sum_insert m,if_pos e]
    omega
  · have h : sample b i (x+1) = sample b i x := by
      ext y
      simp only [mem_sample]
      by_cases t : y=x
      · simp [t,e]
      · omega
    simp [blanks,deficit,h,e]

private theorem next_block (x y : ℕ) (h : x < y) (same : x%b=y%b) :
    x+b ≤ y := by
  have h1 := Nat.mod_add_div x b
  have h2 := Nat.mod_add_div y b
  have lt : x/b < y/b := by
    apply lt_of_not_ge
    intro he
    have := Nat.mul_le_mul_left b he
    omega
  have := Nat.mul_le_mul_left b (show x/b+1 ≤ y/b by omega)
  rw [Nat.mul_add,mul_one] at this
  omega

theorem recent (x b : ℕ) (hb : 0<b) :
    sample b (x%b) x = sample b (x%b) (x+1-b) := by
  ext y
  simp only [mem_sample]
  by_cases same : y%b=x%b
  · by_cases h : y<x
    · have := next_block y x h same
      omega
    · omega
  · simp [same]

theorem finished (hx : x<W) (last : W ≤ x+b) :
    sample b (x%b) (x+1) = sample b (x%b) W := by
  ext y
  simp only [mem_sample]
  by_cases same : y%b=x%b
  · by_cases h : x<y
    · have := next_block x y h same.symm
      omega
    · omega
  · simp [same]

theorem begins (Z : Fin n → Box) (b x : ℕ) (hb : 0<b) :
    (∑ y ∈ sample b (x%b) (x+1), (count Z y b:ℤ)) = starts Z b (x+1) := by
  unfold count starts
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases w : (Z k).w=b
  · simp only [w,and_true,true_and]
    by_cases e : (Z k).x < x+1
    · rw [if_pos e,← sum_filter]
      have eq : (sample b (x%b) (x+1)).filter (fun y => y ∈ (Z k).xs) =
          res b (x%b) (Z k).xs := by
        ext y
        simp only [mem_filter,mem_sample,res,Box.xs,axis_mem]
        constructor
        · exact fun r => ⟨r.2,r.1.2⟩
        · rintro ⟨⟨l,h⟩,m⟩
          refine ⟨⟨?_,m⟩,l,h⟩
          by_contra! bad
          have := next_block x y (by omega) m.symm
          omega
      rw [eq,sum_const,nsmul_eq_mul,Box.xs,w,one_hit _ _ _ (Nat.mod_lt x hb)]
      norm_num
    · rw [if_neg e]
      refine sum_eq_zero fun y hy => if_neg ?_
      have hm := (mem_sample _ _ _ _).mp hy
      intro bad
      have := axis_mem.mp bad
      omega
  · simp [w]

theorem start_mono (Z : Fin n → Box) (b x : ℕ) :
    starts Z b x ≤ starts Z b (x+1) := by
  unfold starts
  refine sum_le_sum fun k _ => ?_
  split_ifs <;> omega

theorem start_nonneg (Z : Fin n → Box) (b x : ℕ) : 0 ≤ starts Z b x := by
  unfold starts
  exact sum_nonneg fun _ _ => by split <;> omega

theorem balance (g : Good Z W H 11 b) (big : 15 ≤ b) (tall : H=6*b+7)
    (hx : x ≤ W) (i : ℕ) :
    (b:ℤ)*deficit Z b i x - blanks Z W H b i x =
    11*(∑ y ∈ sample b i x, (count Z y b:ℤ)) -
      ((sample b i x).card:ℤ)*((b:ℤ)+7) := by
  have eq (y : ℕ) (hy : y ∈ sample b i x) :
      (b:ℤ)*(5-(count Z y 11:ℤ)) - holes (missing Z W H) y =
        11*(count Z y b:ℤ) - ((b:ℤ)+7) := by
    have l := (mem_sample _ _ _ _).mp hy
    have h := height g (by omega) (show y<W by omega)
    have h' := h.trans tall
    have he : (b:ℤ)*(count Z y 11:ℤ)+11*(count Z y b:ℤ)+
        holes (missing Z W H) y = 6*(b:ℤ)+7 := by exact_mod_cast h'
    linear_combination -he
  unfold deficit blanks
  rw [mul_sum,← sum_sub_distrib,sum_congr rfl eq,sum_sub_distrib,← mul_sum,
    sum_const,nsmul_eq_mul]

theorem last_card (x b : ℕ) (hb : 0<b) :
    ((sample b (x%b) (x+1)).card:ℤ)=(x/b:ℕ)+1 := by
  have eq : sample b (x%b) (x+1) = insert x (sample b (x%b) x) := by
    ext y
    simp only [mem_sample,mem_insert]
    by_cases h : y=x
    · simp [h]
    · omega
  rw [eq,card_insert_of_not_mem (by simp [mem_sample])]
  have n := residue_count (Nat.mod_lt x hb) x
  rw [if_neg (lt_irrefl _)] at n
  unfold sample
  omega

theorem current (g : Good Z W H 11 b) (big : 15 ≤ b) (tall : H=6*b+7) (hx : x<W) :
    (b:ℤ)*deficit Z b (x%b) (x+1) - blanks Z W H b (x%b) (x+1) =
      11*starts Z b (x+1) - ((x/b:ℕ)+1:ℤ)*((b:ℤ)+7) := by
  have hb : 0 < b := by omega
  rw [balance g big tall (by omega),begins Z b x hb,last_card x b hb]

theorem zero_le (Z : Fin n → Box) (W H b i x : ℕ) : 0 ≤ blanks Z W H b i x := by
  exact sum_nonneg fun _ _ => Int.ofNat_nonneg _

theorem bound (Z : Fin n → Box) (H b i : ℕ) (hx : x≤W) :
    blanks Z W H b i x ≤ blanks Z W H b i W := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Int.ofNat_nonneg _)
  intro y hy
  rw [mem_sample] at hy ⊢
  omega

theorem sum_loss (Z : Fin n → Box) (W H b : ℕ) (hb : 0<b) :
    ∑ i ∈ range b, blanks Z W H b i W = ((missing Z W H).card:ℤ) := by
  unfold blanks sample res
  simp_rw [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.mod_lt _ hb,if_true]
  unfold holes
  simp only [Nat.cast_sum]
  rw [sum_comm]
  calc
    _ = ∑ _z ∈ missing Z W H, (1:ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      have h : z.1 ∈ axis 0 W := (mem_product.mp (mem_sdiff.mp hz).1).1
      simp [apply_ite Nat.cast,sum_ite_eq,h]
    _ = _ := by simp

theorem locate (Z : Fin n → Box) (big : 15≤b)
    (loss : ((missing Z W H).card:ℤ) = 5*(b:ℤ)-14) :
    ∃ l<b-2, blanks Z W H b l W ≤ 4 := by
  by_contra! h
  have hb : 0<b := by omega
  have lt : (∑ _i ∈ range (b-2), (5:ℤ)) ≤
      ∑ i ∈ range b, blanks Z W H b i W := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (show b-2 ≤ b by omega)) (fun _ _ _ => zero_le _ _ _ _ _ _))
    apply sum_le_sum
    intro i hi
    have := h i (mem_range.mp hi)
    omega
  rw [sum_const,nsmul_eq_mul,card_range,sum_loss Z W H b hb,loss] at lt
  omega

theorem total_sample (g : Good Z W H 11 b) (big : 15 ≤ b)
    (tall : H=6*b+7) (wide : W+2=q*b) (hi : i<b) :
    (b:ℤ)*deficit Z b i W-blanks Z W H b i W =
      11*(total Z b:ℤ)-((q:ℤ)-(if i<b-2 then 0 else 1))*((b:ℤ)+7) := by
  have q1 : 1≤q := by
    by_contra! h
    rw [show q=0 by omega,zero_mul] at wide
    omega
  have eq : W = b-2+b*(q-1) := by
    have h := congrArg (fun x => b*x) (Nat.sub_add_cancel q1)
    simp only [Nat.mul_add,mul_one] at h
    rw [mul_comm q b] at wide
    omega
  have cr : ((sample b i W).card:ℤ)=(q:ℤ)-(if i<b-2 then 0 else 1) := by
    have ca := residue_count hi W
    rw [eq,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at ca
    unfold sample
    rw [eq]
    split_ifs at ca ⊢ <;> omega
  rw [balance g big tall le_rfl,← Nat.cast_sum,cr]
  unfold sample
  rw [g.count_total hi]

def extra (Z : Fin n → Box) (b W l i : ℕ) :=
  deficit Z b i W - deficit Z b l W - (if i<b-2 then 0 else (2:ℤ))

theorem residue (g : Good Z W H 11 b) (big : 15 ≤ b)
    (tall : H=6*b+7) (wide : W+2=q*b) {l : ℕ} (hl : l<b-2) (hi : i<b) :
    blanks Z W H b i W = blanks Z W H b l W +
      (if i<b-2 then 0 else (b:ℤ)-7) + (b:ℤ)*extra Z b W l i := by
  have eq := total_sample g big tall wide hi
  have eq0 := total_sample g big tall wide (show l<b by omega)
  rw [if_pos hl] at eq0
  unfold extra
  split_ifs at eq ⊢ <;> linear_combination eq0 - eq

theorem positive (g : Good Z W H 11 b) (big : 15 ≤ b)
    (tall : H=6*b+7) (wide : W+2=q*b) {l : ℕ} (hl : l<b-2)
    (small : blanks Z W H b l W ≤ 4) (hi : i<b) :
    0 ≤ extra Z b W l i := by
  have eq := residue g big tall wide hl hi
  have z := zero_le Z W H b i W
  apply le_of_not_gt
  intro bad
  have h := mul_le_mul_of_nonneg_left (show extra Z b W l i ≤ -1 by omega)
    (Int.ofNat_nonneg b)
  rw [mul_neg_one] at h
  split at eq <;> omega

theorem budget (g : Good Z W H 11 b) (big : 15 ≤ b) (tall : H=6*b+7)
    (wide : W+2=q*b) {l : ℕ} (hl : l<b-2) (small : blanks Z W H b l W ≤ 4)
    (loss : ((missing Z W H).card:ℤ) = 5*(b:ℤ)-14) :
    blanks Z W H b l W + (∑ i ∈ range b, extra Z b W l i) = 3 ∧
    blanks Z W H b l W ≤ 3 := by
  have hb : 0<b := by omega
  have cost : ∑ i ∈ range b, (if i<b-2 then 0 else (b:ℤ)-7) = 2*((b:ℤ)-7) := by
    let f := fun i => if i<b-2 then 0 else (b:ℤ)-7
    have local0 : ∑ i ∈ range (b-2), f i = 0 :=
      sum_eq_zero fun _ hi => if_pos (mem_range.mp hi)
    have e := sum_range_add f (b-2) 2
    rw [show b-2+2=b by omega,local0] at e
    change (∑ i ∈ range b, f i) = _
    rw [e,sum_range_succ,sum_range_one]
    unfold f
    split_ifs <;> omega
  have tot := sum_loss Z W H b hb
  have e (i : ℕ) (hi : i ∈ range b) := residue g big tall wide hl (mem_range.mp hi)
  rw [sum_congr rfl e,sum_add_distrib,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,cost,← mul_sum,loss] at tot
  have result : blanks Z W H b l W + (∑ i ∈ range b, extra Z b W l i) = 3 := by
    apply mul_left_cancel₀ (show (b:ℤ) ≠ 0 by omega)
    linear_combination tot
  have non : 0 ≤ ∑ i ∈ range b, extra Z b W l i :=
    sum_nonneg fun _ hi => positive g big tall wide hl small (mem_range.mp hi)
  exact ⟨result,by omega⟩

theorem simple (g : Good Z W H 11 b) (big : 15≤b) (len : b=11*d+4)
    (tall : H=6*b+7) (hx : x≤W) (small : blanks Z W H b i x ≤ 3) :
    deficit Z b i x = 3*blanks Z W H b i x := by
  unfold deficit blanks
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have w := (mem_sample _ _ _ _).mp hy
  have e := height g (by omega) (show y<W by omega)
  have hh := e.trans tall
  have v : count Z y 11 ≤ 6 := by
    apply le_of_not_gt
    intro h
    have vv := Nat.mul_le_mul_left b (show 7≤count Z y 11 by omega)
    omega
  have bound : (holes (missing Z W H) y:ℤ) ≤ 3 :=
    le_trans (single_le_sum (fun j _ => Int.ofNat_nonneg (holes (missing Z W H) j)) hy) small
  have eq : 4*count Z y 11 + 11*(d*count Z y 11 + count Z y b)
      + holes (missing Z W H) y = 66*d+31 := by
    calc
      _ = b*count Z y 11 + 11*count Z y b + holes (missing Z W H) y := by
        rw [len]
        ring
      _ = _ := by rw [hh]; omega
  have ts : holes (missing Z W H) y=0 ∨ holes (missing Z W H) y=1 ∨
      holes (missing Z W H) y=2 ∨ holes (missing Z W H) y=3 := by omega
  rcases ts with h|h|h|h <;> omega

theorem vertical (g : Good Z W H 11 b) (big : 15 ≤ b) (len : b=11*d+4)
    (tall : H=6*b+7) (wide : W+2=q*b)
    (nt : n=q*(d+1)+5*m+3) {l : ℕ} (hl : l<b-2)
    (small : blanks Z W H b l W ≤ 3) :
    (total Z 11:ℤ) = 5*m+3-blanks Z W H b l W-
      d*(3*blanks Z W H b l W) := by
  have h := total_sample g big tall wide (show l<b by omega)
  rw [if_pos hl, simple g big len tall le_rfl small] at h
  have sides : (b:ℤ)=11*d+4 := by exact_mod_cast len
  have tot : (total Z b:ℤ) + total Z 11 = q*((d:ℤ)+1)+5*m+3 :=
    by exact_mod_cast (g.tile_total (by omega)).trans nt
  apply mul_left_cancel₀ (show (11:ℤ) ≠ 0 by decide)
  linear_combination h + 11*tot - (3*blanks Z W H b l W+q)*sides

end PalletLoading.PacketProfile
