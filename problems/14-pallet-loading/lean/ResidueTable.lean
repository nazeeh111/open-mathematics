import BarBound

/-! Decomposition of the vacancy counts into one product of indicator
functions and two nonnegative integer addends. -/
namespace PalletLoading.Grids
open Finset Lines

variable {W H a b n : ℕ} {Z : Fin n → Box}

def high (r i : ℕ) : ℕ := if i < r then 1 else 0

def signAt (s : Bool) (r i : ℕ) : ℕ := if s then high r i else 1-high r i

def factor (s : Bool) (b r : ℕ) := if s then r else b-r

def tab (S : Finset (ℕ × ℕ)) (b i j : ℕ) : ℕ :=
  (S.filter fun z => z.1%b=i ∧ z.2%b=j).card

theorem tab_sum (S : Finset (ℕ × ℕ)) (hb : 0<b) (u v : ℕ → ℕ) :
    ∑ z ∈ S, u (z.1%b) * v (z.2%b) =
    ∑ i ∈ range b, ∑ j ∈ range b, u i * v j * tab S b i j := by
  have eq (i j : ℕ) : u i * v j * tab S b i j =
      ∑ z ∈ S, if z.1%b=i then (if z.2%b=j then u i * v j else 0) else 0 := by
    simp only [← ite_and, ← sum_filter, sum_const,smul_eq_mul,tab,Nat.mul_comm (u i * v j)]
  simp_rw [eq]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (s:=range b) (t:=S)]
  refine sum_congr rfl fun z _ => ?_
  have single (i : ℕ) :
      (∑ j ∈ range b, if z.1%b=i then (if z.2%b=j then u i * v j else 0) else 0)
        = if z.1%b=i then u i * v (z.2%b) else 0 := by
    by_cases h : z.1%b=i
    · simp [h, sum_ite_eq, Nat.mod_lt _ hb]
    · simp [h]
  simp only [single]
  simp [sum_ite_eq,Nat.mod_lt _ hb]

theorem tab_ink (S : Finset (ℕ × ℕ)) (b i j : ℕ) :
    (tab S b i j : ℤ) = ∑ z ∈ S, ink b i z.1 * ink b j z.2 := by
  simp [tab,ink,ite_mul,← ite_and, ← sum_filter,and_comm]

private theorem mixed (g : Good Z W H a b) {i j l k : ℕ}
    (hi : i<b) (hj : j<b) (hl : l<b) (hk : k<b) :
    let T := tab (missing Z W H) b
    (T i j:ℤ) - T i k - T l j + T l k =
      ((high (W%b) i:ℤ)-high (W%b) l)*((high (H%b) j:ℤ)-high (H%b) k) := by
  have hc : ∑ z ∈ cover Z, weight b i j l k z = 0 := by
    unfold cover
    rw [sum_biUnion (by intro i _ j _ h; exact g.sep i j h)]
    refine sum_eq_zero fun u _ => ?_
    rw [weight_sum]
    rcases g.dir u with ⟨_,e⟩|⟨e,_⟩
    · rw [Box.ys,e,stripe_zero hj hk,mul_zero]
    · rw [Box.xs,e,stripe_zero hi hl,zero_mul]
  have eq := sum_sdiff g.sub (f:=weight b i j l k)
  rw [hc,add_zero,weight_sum] at eq
  change (∑ z ∈ missing Z W H, weight b i j l k z) = _ at eq
  dsimp only [board,Box.xs,Box.ys] at eq
  dsimp only
  simp only [tab_ink,← sum_sub_distrib,← sum_add_distrib]
  have f (i l L : ℕ) (h : i<b) (e : l<b) :
      (∑ x ∈ axis 0 L, stripe b i l x) = (high (L%b) i:ℤ)-high (L%b) l := by
    simp only [stripe,high,sum_sub_distrib,ink_count,residue_count h,residue_count e]
    split_ifs <;> omega
  rw [← f _ _ _ hi hl,← f _ _ _ hj hk,← eq]
  refine sum_congr rfl fun z _ => ?_
  unfold weight stripe
  ring

def Table (S : Finset (ℕ × ℕ)) (b r t : ℕ) (s : Bool) (f g : ℕ → ℕ) : Prop :=
  ∀ i < b, ∀ j < b, tab S b i j = signAt s r i * signAt s t j + f i + g j

private theorem has_product (g : Good Z W H a b) (hb : 0<b) :
    ∃ s, ∀ i < b, ∀ j < b,
      signAt s (W%b) i * signAt s (H%b) j ≤ tab (missing Z W H) b i j := by
  have pos {i j : ℕ} (hit : (i,j) ∈ shadow b (missing Z W H)) :
      1 ≤ tab (missing Z W H) b i j := by
    obtain ⟨z,h,e⟩ := mem_image.mp hit
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨h,Prod.mk.inj e⟩⟩
  rcases g.blocks (Or.inr rfl) hb with h|h
  · refine ⟨true,fun i _ j _ => ?_⟩
    by_cases hi : i<W%b
    · by_cases hj : j<H%b
      · have hit : (i,j) ∈ upperBlock W H b := by
          simp only [upperBlock,mem_product,axis_mem]
          omega
        simpa [signAt,high,hi,hj] using pos (h hit)
      · simp [signAt,high,hj]
    · simp [signAt,high,hi]
  · refine ⟨false,fun i hi j hj => ?_⟩
    by_cases h₁ : i<W%b
    · simp [signAt,high,h₁]
    by_cases h₂ : j<H%b
    · simp [signAt,high,h₂]
    have hit : (i,j) ∈ lowerBlock W H b := by
      simp only [lowerBlock,mem_product,axis_mem]
      omega
    simpa [signAt,high,h₁,h₂] using pos (h hit)

theorem decompose (g : Good Z W H a b) (hb : 0<b) :
    ∃ s f l, Table (missing Z W H) b (W%b) (H%b) s f l := by
  obtain ⟨s,h⟩ := has_product g hb
  let d := fun i j => tab (missing Z W H) b i j - signAt s (W%b) i * signAt s (H%b) j
  have eq (i j : ℕ) (hi : i<b) (hj : j<b) :
      (d i j:ℤ) = (tab (missing Z W H) b i j:ℤ) -
        (signAt s (W%b) i:ℤ)*signAt s (H%b) j := by
    dsimp only [d]
    rw [Int.natCast_sub (h i hi j hj),Int.natCast_mul]
  have sub (r i j : ℕ) :
      (signAt s r i:ℤ)-signAt s r j =
      (if s then 1 else -1)*((high r i:ℤ)-high r j) := by
    cases s <;> simp only [signAt,high] <;> split_ifs <;> omega
  obtain ⟨k,mem,lo⟩ := exists_min_image (range b) (fun i => d i 0)
    ⟨0,mem_range.mpr hb⟩
  have hk := mem_range.mp mem
  refine ⟨s,fun i => d i 0 - d k 0,fun j => d k j,?_⟩
  intro i hi j hj
  have he := mixed g hi hj hk hb
  have prod :
      ((high (W%b) i:ℤ)-high (W%b) k)*((high (H%b) j:ℤ)-high (H%b) 0) =
      ((signAt s (W%b) i:ℤ)-signAt s (W%b) k)*
      ((signAt s (H%b) j:ℤ)-signAt s (H%b) 0) := by
    rw [sub,sub]
    cases s <;> simp
    ring
  rw [prod] at he
  have hd : (d i j:ℤ)-d i 0-d k j+d k 0=0 := by
    rw [eq i j hi hj,eq i 0 hi hb,eq k j hk hj,eq k 0 hk hb]
    dsimp only at he
    linarith only [he]
  have hl := lo i (mem_range.mpr hi)
  have hu := h i hi j hj
  have hx : tab (missing Z W H) b i j = signAt s (W%b) i*signAt s (H%b) j+d i j :=
    (Nat.add_sub_of_le hu).symm
  change tab (missing Z W H) b i j = signAt s (W%b) i*signAt s (H%b) j + (d i 0 - d k 0) + d k j
  rw [hx]
  have hm : d i j = (d i 0 - d k 0) + d k j := by omega
  rw [hm,add_assoc]

def Indicator (u : ℕ → ℕ) (b r : ℕ) (s : Bool) :=
  ∑ i ∈ range b, u i * signAt s r i

theorem weight_formula {S : Finset (ℕ × ℕ)} {r t : ℕ} {s : Bool} {f g : ℕ → ℕ}
    (d : Table S b r t s f g) (hb : 0<b) (u v : ℕ → ℕ)
    (fu : ∀ i < b, u i * f i = f i) (gv : ∀ j < b, v j * g j = g j) :
    ∑ z ∈ S, u (z.1%b)*v (z.2%b) =
      Indicator u b r s * Indicator v b t s +
      (∑ j ∈ range b, v j)*(∑ i ∈ range b, f i) +
      (∑ i ∈ range b, u i)*(∑ j ∈ range b, g j) := by
  rw [tab_sum S hb,mul_comm (∑ j ∈ range b, v j) (∑ i ∈ range b, f i)]
  simp only [Indicator,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have he := mem_range.mp hi
  have hh := mem_range.mp hj
  calc
    _ = (u i * signAt s r i) * (v j * signAt s t j) +
        (u i * f i) * v j + u i * (v j * g j) := by
      rw [d i he j hh]
      ring
    _ = _ := by rw [fu i he,gv j hh]

theorem indicator_eval {r : ℕ} (le : r≤b) (u : ℕ → ℕ) (s : Bool) :
    Indicator u b r s = factor s (∑ i ∈ range b, u i) (∑ i ∈ range r, u i) := by
  have hh : Indicator u b r true = ∑ i ∈ range r, u i := by
    have eq : (range b).filter (fun i => i<r) = range r := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    simp only [Indicator,signAt,if_true,high,mul_ite,mul_one,mul_zero,← sum_filter,eq]
  cases s
  · have sum : Indicator u b r true + Indicator u b r false = ∑ i ∈ range b, u i := by
      unfold Indicator
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i<r <;> simp [signAt,high,h]
    simp only [factor,Bool.false_eq_true,if_false]
    omega
  · exact hh

def wasteValue (s : Bool) (W H b E : ℕ) :=
  factor s b (W%b) * factor s b (H%b) + b*E

theorem actual {S : Finset (ℕ × ℕ)} {s : Bool} {f g : ℕ → ℕ}
    (t : Table S b (W%b) (H%b) s f g) (hb : 0<b) :
    S.card = wasteValue s W H b ((∑ i ∈ range b, f i) + ∑ j ∈ range b, g j) := by
  have e := weight_formula t hb (fun _ => 1) (fun _ => 1)
    (fun i _ => one_mul _) (fun j _ => one_mul _)
  rw [indicator_eval (Nat.mod_lt W hb).le,indicator_eval (Nat.mod_lt H hb).le] at e
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at e
  rw [wasteValue,mul_add,← add_assoc]
  exact e

#print axioms decompose
#print axioms weight_formula
#print axioms actual
end PalletLoading.Grids
