import ThreeSquares
import PhaseCounts
import SamplePeaks
import Normalize

/-! One unit of loss after dividing by the long side. The two possible
distributions of vacancies are excluded by different sample arguments. -/
namespace PalletLoading.OneSample
open Finset Lines Grids Samples Peaks Phases
variable {n W H a b x i j m r q L u : ℕ} {Z : Fin n → Box}

private def loss (S : Finset (ℕ × ℕ)) (b i : ℕ) :=
  ∑ z ∈ S, if z.1%b=i then 1 else 0

private theorem sum_loss (S : Finset (ℕ × ℕ)) (hb : 0<b) :
    ∑ i ∈ range b, loss S b i = S.card := by
  unfold loss
  rw [sum_comm]
  simp [sum_ite_eq,Nat.mod_lt _ hb]

private theorem sample_loss (Z : Fin n → Box) (W H b i : ℕ) :
    ∑ x ∈ cols W b i, holes (missing Z W H) x =
    loss (missing Z W H) b i := by
  unfold holes loss
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hx := (mem_product.mp (mem_sdiff.mp hz).1).1
  change z.1 ∈ axis 0 W at hx
  rw [sum_ite_eq]
  simp [cols,res,hx]

private theorem locate_zero {S : Finset (ℕ × ℕ)} (hs : S.card = b) (hb : 0 < b)
    (hi : i < b) (large : 1 < loss S b i) :
    ∃ j < b, loss S b j = 0 := by
  by_contra! h
  have lt : (∑ _j ∈ range b, (1 : ℕ)) < ∑ j ∈ range b, loss S b j :=
    sum_lt_sum (fun j hj => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (h j (mem_range.mp hj))))
      ⟨i, mem_range.mpr hi, large⟩
  rw [sum_loss S hb,hs] at lt
  simp at lt

private theorem split_sample (p : Good Z W H a b) (ne : a ≠ b)
    (hi : i < b) :
    a * total Z b + b * uses Z W a b i + loss (missing Z W H) b i =
    (cols W b i).card * H := by
  have he : (∑ x ∈ cols W b i, (a*count Z x b + b*count Z x a +
      holes (missing Z W H) x)) = ∑ _x ∈ cols W b i, H := by
    refine sum_congr rfl fun x hx => ?_
    rw [add_comm (a*_)]
    apply height p ne
    have := axis_mem.mp (mem_filter.mp hx).1
    omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      sample_loss,sum_const,smul_eq_mul] at he
  unfold cols at he
  rw [p.count_total hi] at he
  exact he


/-- Arithmetic data for the all-width example. The height is strictly
between (B+1)b and (B+1)b+a, and parameter z inverts b modulo a. -/
structure Case (W H a b u B q m r z L : ℕ) : Prop where
  short : 5 ≤ a
  long : a < b
  bands : 2 ≤ B
  few : B < a
  inverse : z*b=a*L+1
  zmin : 2 ≤ z
  zmax : z+1 < a
  different : z ≠ B
  fill : H=a*u+b*B
  top : b*(B+1) < H
  limit : H < b*(B+1)+a
  rich : u < L
  width : W=q*b
  phase : W=r+a*m
  head : 0 < r
  tail : r+1 < a
  units : B*r=a+1

variable {B z : ℕ}

private theorem column (p : Good Z W H a b) (c : Case W H a b u B q m r z L)
    (hx : x<W) (few : holes (missing Z W H) x ≤ 1) :
    count Z x a + z*holes (missing Z W H) x = B ∧
    count Z x b = u + L*holes (missing Z W H) x := by
  let v := count Z x a
  let t := holes (missing Z W H) x
  have eq : b*v + a*count Z x b + t = H := height p c.long.ne hx
  have small : v ≤ B+1 := by
    by_contra! hv
    have l := Nat.mul_le_mul_left b (show B+1+1 ≤ v by omega)
    rw [Nat.mul_add b (B+1),mul_one] at l
    have := c.limit
    have := c.long
    omega
  have side := c.inverse
  have he : v + z*t + a*(L*v + z*count Z x b) = B + a*(z*u + B*L) := by
    calc
      _ = z*(b*v+a*count Z x b+t) := by
        rw [show z*(b*v+a*count Z x b+t) =
          z*b*v + z*a*count Z x b + z*t by ring,side]
        ring
      _ = _ := by rw [eq,c.fill,show z*(a*u+b*B)=z*a*u+z*b*B by ring,side]; ring
  have hm : (v+z*t)%a = B%a := by
    simpa only [Nat.add_mul_mod_self_left] using congrArg (·%a) he
  rw [Nat.mod_eq_of_lt c.few] at hm
  change t ≤ 1 at few
  have sz := Nat.mul_le_mul_left z few
  rw [mul_one] at sz
  have := c.zmax
  have := c.few
  have ve : v+z*t=B := by
    by_cases lt : v+z*t < a
    · rwa [Nat.mod_eq_of_lt lt] at hm
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hm
      omega
  refine ⟨ve,?_⟩
  have ze : b*(z*t) = a*(L*t)+t := by
    rw [← mul_assoc,mul_comm b z,side]; ring
  rw [c.fill,← ve,Nat.mul_add b v,ze] at eq
  have := c.short
  change count Z x b = u + L*t
  apply Nat.eq_of_mul_eq_mul_left (show 0<a by omega)
  rw [Nat.mul_add]
  omega

private theorem some_peak (p : Good Z W H a b) (c : Case W H a b u B q m r z L)
    (few : ∀ x<W, holes (missing Z W H) x ≤ 1) (hx : x<W)
    (e : holes (missing Z W H) x = 1) :
    count Z x a = B-z ∧ 0 < B-z ∧ count Z x b = u+L := by
  obtain ⟨v,h⟩ := column p c hx (few x hx)
  rw [e,mul_one] at h v
  have := c.different
  omega

private theorem span (Z : Fin n → Box) (b x : ℕ) :
    count Z x b ≤ count Z (x+1) b +
      if b ≤ x+1 then count Z (x+1-b) b else 0 := by
  have eq : (if b ≤ x+1 then count Z (x+1-b) b else 0) =
      ∑ i, if b ≤ x+1 then
        (if x+1-b ∈ (Z i).xs ∧ (Z i).w=b then (1:ℕ) else 0) else 0 := by
    by_cases he : b ≤ x+1 <;> simp [he,count]
  rw [eq]
  unfold count
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Box.xs,axis_mem]
  split_ifs <;> omega

private theorem rigid (Z : Fin n → Box) (a : ℕ) :
    phase Z 0 a 0 = count Z 0 a := by
  unfold phase count
  refine sum_congr rfl fun i _ => ?_
  by_cases e : 0 ∈ (Z i).xs
  · have z : (Z i).x=0 := Nat.eq_zero_of_le_zero (axis_mem.mp e).1
    simp [e,z]
  · simp [e]

private theorem full_block (p : Good Z W H a b) (c : Case W H a b u B q m r z L)
    (few : ∀ x<W, holes (missing Z W H) x ≤ 1)
    (first : x<W) (atx : holes (missing Z W H) x = 1)
    (minx : ∀ i<x, holes (missing Z W H) i = 0) :
    ∀ j:ℕ, x ≤ j → j < W → j < x+b → holes (missing Z W H) j = 1 := by
  intro j
  induction j with
  | zero =>
    intro h _ _
    rwa [show 0=x by omega]
  | succ j ih =>
    intro h w s
    rcases h.eq_or_lt with eq|lt
    · rwa [← eq]
    have atj := ih (by omega) (by omega) (by omega)
    have a1 := (some_peak p c few (by omega) atj).2.2
    have lim : (if b ≤ j+1 then count Z (j+1-b) b else 0) ≤ u := by
      split
      · have low : j+1-b < x := by omega
        have prev := (column p c (low.trans first) (few _ (by omega))).2
        rw [minx _ low,mul_zero,add_zero] at prev
        exact prev.le
      · omega
    have sp := span Z b j
    have := c.rich
    have e := (column p c w (few _ w)).2
    have f := few (j+1) w
    by_contra! ne
    rw [show holes (missing Z W H) (j+1)=0 by omega, mul_zero] at e
    omega

private theorem all_loss (Z : Fin n → Box) (W H : ℕ) :
    ∑ i ∈ axis 0 W, holes (missing Z W H) i = (missing Z W H).card := by
  unfold holes
  rw [sum_comm]
  calc
    _ = ∑ _z ∈ missing Z W H, (1:ℕ) := by
      refine sum_congr rfl fun z hz => ?_
      rw [sum_ite_eq]
      have h := (mem_product.mp (mem_sdiff.mp hz).1).1
      exact if_pos h
    _ = _ := by simp

private theorem single_run (p : Good Z W H a b) (c : Case W H a b u B q m r z L)
    (few : ∀ x<W, holes (missing Z W H) x ≤ 1)
    (hs : (missing Z W H).card=b) :
    ∃ x<W, ∀ j<W, holes (missing Z W H) j =
      if x ≤ j ∧ j < x+b then 1 else 0 := by
  let S := missing Z W H
  have tot : ∑ j ∈ axis 0 W, holes S j = b := (all_loss _ _ _).trans hs
  have ha := c.short
  have hb := c.long
  have non : ∃ i : ℕ, i < W ∧ holes S i = 1 := by
    by_contra! e
    have f : ∑ j ∈ axis 0 W, holes S j = 0 := by
      apply sum_eq_zero
      intro j hj
      have w : j < W := by have := axis_mem.mp hj; omega
      have hn := e j w
      have hm : holes S j ≤ 1 := few j w
      omega
    omega
  classical
  let x := Nat.find non
  have hx : x < W ∧ holes S x=1 := Nat.find_spec non
  have pre (i : ℕ) (hi : i<x) : holes S i=0 := by
    have ne : ¬(i<W ∧ holes S i=1) := Nat.find_min non hi
    have f : holes S i ≤ 1 := few i (by omega)
    omega
  have atb := full_block p c few hx.1 hx.2 pre
  refine ⟨x,hx.1,?_⟩
  intro j w
  split
  · rename_i h
    exact atb j h.1 w h.2
  · rename_i h
    by_cases h0 : j<x
    · exact pre _ h0
    have hj : x+b ≤ j := by omega
    have sub : insert j (axis x b) ⊆ axis 0 W := by
      intro i hi
      simp only [mem_insert,axis_mem] at hi ⊢
      omega
    have sum := sum_le_sum_of_subset_of_nonneg (f := holes S) sub
      (fun _ _ _ => Nat.zero_le _)
    have run : ∑ i ∈ axis x b, holes S i = b := by
      have he (i : ℕ) (hi : i ∈ axis x b) : holes S i=1 := by
        have li := axis_mem.mp hi
        exact atb i li.1 (by omega) li.2
      rw [sum_congr rfl he,sum_const,smul_eq_mul,axis_card,mul_one]
    rw [sum_insert (by simp [axis_mem]; omega), run, tot] at sum
    change holes S j=0
    omega

private theorem many (p : Good Z W H a b) (c : Case W H a b u B q m r z L)
    (hs : (missing Z W H).card=b) (wr : W%a=r) :
    ∃ x<W, 1 < holes (missing Z W H) x := by
  by_contra! few
  obtain ⟨x,w,block⟩ := single_run p c few hs
  have val (j : ℕ) (wj : j<W) : count Z j a =
      if x ≤ j ∧ j < x+b then B-z else B := by
    have ht := (column p c wj (few j wj)).1
    rw [block j wj] at ht
    split_ifs at ht ⊢ <;> simp only [mul_one,mul_zero] at ht <;> omega
  have gap := (some_peak p c few w (by
    rw [block x w,if_pos (by have := c.long; omega)])).2.1
  have bound (j : ℕ) (wj : j<W) :
      (if j < x then B else B-z) ≤ phase Z j a 0 := by
    induction j with
    | zero =>
      rw [rigid,val 0 wj]
      split_ifs <;> omega
    | succ j ih =>
      have old := ih (by omega)
      have h := Phases.change Z j a 0
      rw [val j (by omega),val (j+1) wj] at h
      unfold atPhase at h
      split_ifs at h old ⊢ <;> simp only [mul_one,mul_zero] at h <;> omega
  have last : phase Z W a 0=0 := by
    apply sum_eq_zero
    intro i _
    apply if_neg
    rintro ⟨e,_⟩
    have := axis_mem.mp (p.xL i e)
    omega
  have k := bound (W-1) (by omega)
  have hr := c.head
  have eq : W-1+1=W := by omega
  have h := stable Z (x:=W-1) (m:=a) (j:=0) (by rw [eq,wr]; omega)
  rw [eq,last] at h
  split at k <;> omega

private theorem by_class {S : Finset (ℕ × ℕ)} (hs : S.card=b)
    (h : loss S b i = b) : ∀ z ∈ S, z.1%b=i := by
  intro z hz
  by_contra ne
  have lt : loss S b i < ∑ _w ∈ S, (1 : ℕ) := by
    unfold loss
    refine sum_lt_sum (fun w _ => ?_) ⟨z, hz, ?_⟩
    · split <;> omega
    · simp [ne]
  simp [h,hs] at lt


private theorem concentrate (p : Good Z W H a b) (c : Case W H a b u B q m r z L)
    (wr : W%a=r) (hs : (missing Z W H).card=b) :
    total Z b=q*u ∧ ∃ i<b, ∀ z ∈ missing Z W H, z.1%b=i := by
  have ha := c.short
  have hb := c.long
  have wq := c.width
  let S := missing Z W H
  obtain ⟨x,hx,f⟩ := many p c hs wr
  let i := x%b
  have hi : i < b := Nat.mod_lt x (by omega)
  have large : 1 < loss S b i := by
    apply lt_of_lt_of_le f
    rw [← sample_loss]
    exact single_le_sum (f := holes S) (fun y _ => Nat.zero_le _)
      (show x ∈ cols W b i by simp [cols,res,axis_mem,hx,i])
  obtain ⟨j,hj,z⟩ := locate_zero hs (by omega) hi large
  have w (l : ℕ) (hl : l<b) : (cols W b l).card=q := by
    have m : W%b=0 := by exact Nat.mod_eq_zero_of_dvd ⟨q, wq.trans (mul_comm q b)⟩
    have d : W/b=q := by rw [wq, mul_comm q b,Nat.mul_div_cancel_left _ (by omega)]
    have h := residue_count hl W
    rw [m,d,if_neg (by omega)] at h
    unfold cols
    omega
  have regular (y : ℕ) (hy : y ∈ cols W b j) : count Z y b=u := by
    have sf : holes S y ≤ loss S b j := by
      rw [← sample_loss]
      exact single_le_sum (fun _ _ => Nat.zero_le _) hy
    have hy' : y < W := by have := axis_mem.mp (mem_filter.mp hy).1; omega
    change loss S b j = 0 at z
    have zero : holes S y = 0 := by omega
    have h := (column p c hy' (le_trans zero.le (by decide))).2
    rw [zero,mul_zero,add_zero] at h
    exact h
  have totalH : total Z b=q*u := by
    have h : ∑ y ∈ cols W b j, count Z y b = total Z b := p.count_total hj
    rw [← h,sum_congr rfl regular,sum_const,smul_eq_mul,w j hj]
  refine ⟨totalH, i, hi, by_class hs ?_⟩
  have sz := split_sample p c.long.ne hi
  rw [w i hi,totalH] at sz
  have eq : loss S b i+b*uses Z W a b i=b*(q*B) := by
    unfold S
    apply Nat.add_left_cancel (n:=a*(q*u))
    calc
      _ = a*(q*u) + b*uses Z W a b i + loss (missing Z W H) b i := by ring
      _ = _ := by rw [sz,c.fill]; ring
  have le : loss S b i ≤ b := by
    calc
      _ ≤ ∑ _w ∈ S, (1:ℕ) := by
        unfold loss
        apply sum_le_sum
        intro z _
        split <;> omega
      _ = b := by simp [S,hs]
  have lower : uses Z W a b i < q*B := by
    apply lt_of_not_ge
    intro g
    have := Nat.mul_le_mul_left b g
    omega
  have l := Nat.mul_le_mul_left b (show uses Z W a b i+1 ≤ q*B by omega)
  rw [Nat.mul_add,Nat.mul_one] at l
  change loss S b i = b
  omega

private theorem tall_line (p : Good Z W H a b) (ne : a ≠ b)
    (top : b*(B+1) < H) (gap : H < b*(B+1)+a) (ab : a<b) (hi : i<a)
    (hi' : W%a ≤ i) (mv : W/a=m) (tot : total Z a=m*B+1) :
    ∃ x < W, x%a=i ∧ count Z x b=0 ∧ 0 < holes (missing Z W H) x := by
  have one : ∃ x ∈ cols W a i, B+1 ≤ count Z x a := by
    by_contra! hm
    have e : total Z a ≤ ∑ _x ∈ cols W a i, B :=
      (p.count_total hi).symm.le.trans (sum_le_sum fun x hx => by
        have := hm x hx
        omega)
    have sz := residue_count hi W
    rw [if_neg (by omega),mv] at sz
    rw [sum_const,smul_eq_mul] at e
    have cc : (res a i (axis 0 W)).card = m := by omega
    unfold cols at e
    rw [cc] at e
    omega
  obtain ⟨x,hx,c⟩ := one
  obtain ⟨atx,ri⟩ := mem_filter.mp hx
  have w : x<W := by have := axis_mem.mp atx; omega
  have h := height p ne w
  have b4 := Nat.mul_le_mul_left b c
  have le : count Z x b=0 := by
    by_contra! h1
    have lt := Nat.mul_le_mul_left a (show 1 ≤ count Z x b by omega)
    rw [mul_one] at lt
    omega
  refine ⟨x,w,ri,le,?_⟩
  rw [le,mul_zero,add_zero] at h
  rcases c.eq_or_lt with cf|cf
  · rw [← cf] at h
    omega
  · have b5 := Nat.mul_le_mul_left b (show B+1+1 ≤ count Z x a by omega)
    rw [Nat.mul_add b (B+1),mul_one] at b5
    omega

private theorem before {S : Finset (ℕ × ℕ)}
    (ev : ∀ z ∈ S, z.1%b=i) (x : ℕ) :
    enters S x b i = ∑ z ∈ S, if z.1 ≤ x then 1 else 0 := by
  exact sum_congr rfl fun z hz => by simp [atPhase,ev z hz]

private theorem rising {S : Finset (ℕ × ℕ)}
    (ev : ∀ z ∈ S, z.1%b=i) {x y : ℕ} (lt : x<y) (hy : 0<holes S y) :
    enters S x b i < enters S y b i := by
  obtain ⟨z,hz,eq⟩ : ∃ z ∈ S, z.1=y := by
    by_contra! h
    have zz : holes S y = 0 := sum_eq_zero fun z hz => if_neg (h z hz)
    omega
  rw [before ev x, before ev y]
  refine sum_lt_sum (fun z _ => ?_) ⟨z,hz,?_⟩
  · split <;> split <;> omega
  · simp [eq,lt]

private theorem positive {S : Finset (ℕ × ℕ)}
    (ev : ∀ z ∈ S, z.1%b=i) (hx : 0<holes S x) :
    0 < enters S x b i ∧ enters S x b i ≤ S.card := by
  rw [before ev x]
  have e : holes S x ≤ ∑ z ∈ S, if z.1 ≤ x then 1 else 0 := by
    unfold holes
    exact sum_le_sum fun _ _ => by split <;> split <;> omega
  refine ⟨hx.trans_le e, ?_⟩
  calc
    _ ≤ ∑ _z ∈ S, (1:ℕ) := sum_le_sum fun _ _ => by split <;> omega
    _ = _ := by simp

private theorem congruent (p : Good Z W H a b) (ne : a ≠ b)
    (hb : 1<b) (ev : ∀ z ∈ missing Z W H, z.1%b=i)
    (hx : x<W) (empty : count Z x b=0) :
    enters (missing Z W H) x b i ≡ H*atPhase b i 0 [MOD b] := by
  have swap : Good Z W H b a :=
    ⟨fun k => (p.dir k).symm,p.xL,p.yL,p.sep⟩
  have ph := phase_le Z x b i
  have ep : exits (missing Z W H) x b i=0 := by
    unfold exits
    refine sum_eq_zero fun z hz => ?_
    have no : (z.1+1)%b ≠ i := by
      intro eq
      have h : z.1+1 ≡ z.1 [MOD b] := eq.trans (ev z hz).symm
      have k := Nat.ModEq.add_left_cancel' z.1 (show z.1+1 ≡ z.1+0 [MOD b] from h)
      change 1%b=0%b at k
      rw [Nat.mod_eq_of_lt hb,Nat.zero_mod] at k
      contradiction
    simp [atPhase,no]
  simpa [ep,show phase Z x b i=0 by omega] using prefix_law swap ne.symm hx i

private theorem unique_peak (p : Good Z W H a b) (ne : a ≠ b) (hb : 1<b)
    (hs : (missing Z W H).card=b) (ev : ∀ z ∈ missing Z W H, z.1%b=i)
    {x y : ℕ} (hx : x<W) (hy : y<W)
    (ex : count Z x b=0) (ey : count Z y b=0)
    (fx : 0 < holes (missing Z W H) x) (fy : 0 < holes (missing Z W H) y) :
    x=y := by
  let S := missing Z W H
  have mod := (congruent p ne hb ev hx ex).trans (congruent p ne hb ev hy ey).symm
  have eq : enters S x b i = enters S y b i := by
    obtain ⟨x0,x1⟩ := positive ev fx
    obtain ⟨y0,y1⟩ := positive ev fy
    have adj : enters S x b i - 1 ≡ enters S y b i - 1 [MOD b] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel x0,Nat.sub_add_cancel y0]
      exact mod
    have bd := adj.eq_of_lt_of_lt (by unfold S; omega) (by unfold S; omega)
    unfold S at *
    omega
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((rising ev h fy).ne eq)
  · exact h
  · exact False.elim ((rising ev h fx).ne eq.symm)

theorem exclude (c : Case W H a b u B q m r z L) :
    ¬ RealPacks W H a b (q*u+m*B+1) := by
  intro pack
  obtain ⟨Z,p⟩ := integer_boxes pack
  have area : W*H=(q*u+m*B+1)*(a*b)+b := by
    calc
      _ = W*(a*u) + W*(b*B) := by rw [c.fill,mul_add]
      _ = q*b*(a*u) + (r+a*m)*(b*B) := by rw [← c.phase, ← c.width]
      _ = (q*u+m*B)*(a*b)+b*(B*r) := by ring
      _ = _ := by rw [c.units]; ring
  have hs := p.waste area
  have ha := c.short
  have hb := c.long
  have lt := c.tail
  have w0 : W%a=r := by rw [c.phase,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have w1 : W/a=m := by
    rw [c.phase,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
  obtain ⟨t,i,_,ev⟩ := concentrate p c w0 hs
  have tot : total Z a=m*B+1 := by have := p.tile_total hb.ne; omega
  obtain ⟨x,hx,rx,ex,fx⟩ :=
    tall_line p hb.ne c.top c.limit hb (show r<a by omega) w0.le w1 tot
  obtain ⟨y,hy,ry,ey,fy⟩ :=
    tall_line p hb.ne c.top c.limit hb lt (by omega) w1 tot
  have := unique_peak p hb.ne (by omega) hs ev hx hy ex ey fx fy
  rw [this,ry] at rx
  omega

private theorem lower (c : Case W H a b u B q m r z L) :
    RealPacks W H a b (q*u+m*B) := by
  let bottom : Box := ⟨0,0,W,a*u⟩
  let above : Box := ⟨0,0,a*m,b*B⟩
  have bd : Aligned a b bottom :=
    Or.inr ⟨⟨q,c.width.trans (mul_comm _ _)⟩, dvd_mul_right _ _⟩
  have ad : Aligned a b above := Or.inl ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  have bf : Within W (a*u) bottom := by simp [Within,bottom]
  have af : Within W (b*B) above := by
    have := c.phase
    simp [Within,above]
    omega
  have h := (one bottom bd bf).above (one above ad af)
  have area : bottom.w*bottom.h + above.w*above.h=(q*u+m*B)*(a*b) := by
    dsimp [bottom,above]
    rw [c.width]
    ring
  rw [area,← c.fill] at h
  have := c.long
  have := c.short
  exact h.sound (by omega) (by omega)

theorem sharp (c : Case W H a b u B q m r z L) (n : ℕ) :
    RealPacks W H a b n ↔ n ≤ q*u+m*B := by
  refine ⟨fun f => ?_, fun h => Samples.restrict (lower c) h⟩
  by_contra! bad
  exact exclude c (Samples.restrict f (by omega))

theorem original {A D s t g : ℕ} (hg : 0<g) (ds : g ∣ s) (dt : g ∣ t)
    (c : Case (A/g) (D/g) (s/g) (t/g) u B q m r z L) (n : ℕ) :
    RealPacks A D s t n ↔ n ≤ q*u+m*B := by
  rw [normalize_factor hg ds dt]
  exact sharp c n

theorem example32 (n : ℕ) : RealPacks 32 34 5 8 n ↔ n ≤ 26 := by
  exact sharp (show Case 32 34 5 8 2 3 4 6 2 2 3 from by constructor <;> decide) n

theorem example1139 (n : ℕ) : RealPacks 1139 271 14 67 n ↔ n ≤ 328 := by
  exact sharp (show Case 1139 271 14 67 5 3 17 81 5 9 43 from by
    constructor <;> decide) n

#print axioms example1139
#print axioms sharp
#print axioms original
#print axioms example32


private theorem area_upper (pack : RealPacks W H a b n) :
    n*(a*b) ≤ W*H := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  have h := card_le_card g.sub
  unfold cover at h
  rw [card_biUnion (by intro i _ j _ ne; exact g.sep i j ne)] at h
  have ac (i : Fin n) : (Z i).cells.card = a*b := by
    rw [Box.size]
    rcases g.dir i with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,Nat.mul_comm]
  rw [sum_congr rfl (fun i _ => ac i)] at h
  simpa [board] using h

/-- The one-tile improvement uses a converted column of width b, followed
by whole tiles of width a. The latter part may be empty. -/
private theorem extra_grid (ha : 5 ≤ a) (hb : a < b)
    (fill : H=a*u+b*B) (w : W=q*b) (split : W=r+a*m)
    (ph : b%a=r) (hr : 0<r) (inv : B*b=a*L+1) (units : B*r=a+1) :
    RealPacks W H a b n ↔ n ≤ q*u+m*B+1 := by
  have pos : 0<a := by omega
  have area : W*H=(q*u+m*B+1)*(a*b)+b := by
    calc
      _ = W*(a*u) + W*(b*B) := by rw [fill,mul_add]
      _ = q*b*(a*u) + (r+a*m)*(b*B) := by rw [← split, ← w]
      _ = (q*u+m*B)*(a*b)+b*(B*r) := by ring
      _ = _ := by rw [units]; ring
  constructor
  · intro pack
    have e := area_upper pack
    by_contra! h
    have he := Nat.mul_le_mul_right (a*b) (show q*u+m*B+1+1 ≤ n by omega)
    rw [Nat.add_mul _ 1, one_mul] at he
    have := Nat.mul_le_mul_right b ha
    omega
  · intro lim
    have le : b ≤ W := by
      have q1 : 1 ≤ q := by
        by_contra! bad
        rw [show q=0 by omega,zero_mul] at w
        omega
      have := Nat.mul_le_mul_right b q1
      omega
    have e : a ∣ W-b := by
      have de := Nat.mod_add_div b a
      rw [ph] at de
      have ge : b/a ≤ m := by
        by_contra! hc
        have := Nat.mul_le_mul_left a (show m+1 ≤ b/a by omega)
        rw [mul_add,mul_one] at this
        omega
      refine ⟨m-b/a,?_⟩
      rw [Nat.mul_sub]
      omega
    let base : Box := ⟨0,0,W,a*u⟩
    let front : Box := ⟨0,0,b,a*L⟩
    let rest : Box := ⟨0,0,W-b,b*B⟩
    have al : Aligned a b base :=
      .inr ⟨⟨q,w.trans (mul_comm _ _)⟩,dvd_mul_right _ _⟩
    have af : Aligned a b front := .inr ⟨dvd_refl _,dvd_mul_right _ _⟩
    have ar : Aligned a b rest := .inl ⟨e,dvd_mul_right _ _⟩
    have f : Within W (a*u) base := by simp [Within,base]
    have g : Within b (b*B) front := by
      simp [Within,front]
      rw [mul_comm b B,inv]
      omega
    have l : Within (W-b) (b*B) rest := by simp [Within,rest]
    have upper := (one front af g).next (one rest ar l)
    rw [Nat.add_sub_of_le le] at upper
    have h := (one base al f).above upper
    have eq : base.w*base.h+(front.w*front.h+rest.w*rest.h) =
        (q*u+m*B+1)*(a*b) := by
      apply Nat.add_right_cancel (m:=b)
      rw [← area,fill]
      dsimp [base,front,rest]
      calc
        _ = W*(a*u)+b*(a*L+1)+(W-b)*(b*B) := by ring
        _ = W*(a*u)+(b+(W-b))*(b*B) := by rw [← inv]; ring
        _ = _ := by rw [Nat.add_sub_of_le le,mul_add]
    rw [eq,← fill] at h
    exact Samples.restrict (h.sound pos (by omega)) lim

/-- Both values in the formula for one extra tile. Inputs are the ordinary
Euclidean divisions for the two axes and the inverse relation zb = aL+1. -/
theorem complete {d t : ℕ} (ha : 5≤a) (hb : a<b) (hB : 2≤B) (f : B<a)
    (lo : 2≤z) (hi : z+1<a) (inv : z*b=a*L+1)
    (side : b=t+a*d) (lt : t<a) (pt : 0<t)
    (fill : H=a*(d+1)+b*B) (w : W=q*b)
    (split : W=r+a*m) (units : B*r=a+1) (n : ℕ) :
    RealPacks W H a b n ↔ n ≤ q*(d+1)+m*B+(if z=B then 1 else 0) := by
  have hr : 0<r := by
    by_contra! h
    rw [show r=0 by omega,mul_zero] at units
    omega
  have tail : r+1<a := by have := Nat.mul_le_mul_right r hB; omega
  by_cases e : z=B
  · rw [if_pos e]
    rw [e] at inv
    have ph : b%a=r := by
      have both : b+a*b = r+a*(L*r) := by
        calc
          _ = b*(B*r) := by rw [units]; ring
          _ = (a*L+1)*r := by rw [← inv]; ring
          _ = _ := by ring
      have he := congrArg (·%a) both
      simp only [Nat.add_mul_mod_self_left] at he
      rwa [Nat.mod_eq_of_lt (show r<a by omega)] at he
    exact extra_grid ha hb fill w split ph hr inv units
  rw [if_neg e,add_zero]
  apply sharp (u:=d+1) (r:=r) (z:=z) (L:=L)
  refine ⟨ha,hb,hB,f,inv,lo,hi,e,fill,?_,?_,?_,w,split,hr,tail,units⟩
  · rw [fill,mul_add b,mul_one,mul_add a,mul_one]; omega
  · rw [fill,mul_add b,mul_one,mul_add a,mul_one]; omega
  · by_contra! h
    have h1 := Nat.mul_le_mul_left a h
    have h2 := Nat.mul_le_mul_right b lo
    rw [mul_add,mul_one] at h1
    omega

theorem example48 (n : ℕ) : RealPacks 48 26 5 8 n ↔ n ≤ 31 := by
  exact complete (a:=5) (b:=8) (B:=2) (z:=2) (L:=3) (t:=3) (d:=1)
    (H:=26) (W:=48) (q:=6) (r:=3) (m:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) n

#print axioms complete
#print axioms example48

theorem complete_original {A D a₀ b₀ g d t : ℕ}
    (hg : 0<g) (da : g ∣ a₀) (db : g ∣ b₀)
    (w0 : A/g=W) (h0 : D/g=H) (a0 : a₀/g=a) (b0 : b₀/g=b)
    (ha : 5≤a) (hb : a<b) (hB : 2≤B) (f : B<a)
    (lo : 2≤z) (hi : z+1<a) (inv : z*b=a*L+1)
    (side : b=t+a*d) (lt : t<a) (pt : 0<t)
    (fill : H=a*(d+1)+b*B) (w : W=q*b)
    (split : W=r+a*m) (units : B*r=a+1) (n : ℕ) :
    RealPacks A D a₀ b₀ n ↔ n ≤ q*(d+1)+m*B+(if z=B then 1 else 0) := by
  rw [normalize_factor hg da db,w0,h0,a0,b0]
  exact complete ha hb hB f lo hi inv side lt pt fill w split units n

#print axioms complete_original

end PalletLoading.OneSample
