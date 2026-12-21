import PhaseCounts
import SamplePeaks
import ThreeSquares
import Normalize

/-! A prefix inequality for three consecutive residues.  The sum of the
three clipped flows can increase by three in a single column only when
the old sum is a multiple of three. -/
namespace PalletLoading.OrderedColumns
open Finset Lines Grids Samples Peaks Phases

variable {n W H b x : ℕ} {Z : Fin n → Box}

def clip (x : ℤ) : ℤ := max 0 (min 3 x)

private theorem clip_le (x y : ℤ) : clip y ≤ clip x + max 0 (y-x) := by
  unfold clip
  omega

private theorem limits (x : ℤ) : 0 ≤ clip x ∧ clip x ≤ 3 := by
  unfold clip
  omega

private theorem clip_mono {x y : ℤ} (h : x ≤ y) : clip x ≤ clip y :=
  max_le_max le_rfl (min_le_min le_rfl h)

def level (u : ℕ → ℤ) : ℤ := clip (u 0) + clip (u 1) + clip (u 2)
def sorted (u : ℕ → ℤ) : Prop := u 2 ≤ u 1 ∧ u 1 ≤ u 0

private theorem increment (u v : ℕ → ℤ) (r : ℕ) (d : ℤ) (a : sorted u) (b : sorted v)
    (step : ∀ i, v i = u i + if r = i then d else 0) :
    level v ≤ level u + max 0 d ∧
    (level v = level u + 3 → level u % 3 = 0) := by
  have a01 := clip_mono a.2
  have a12 := clip_mono a.1
  have b01 := clip_mono b.2
  have b12 := clip_mono b.1
  have a0 := limits (u 0)
  have a2 := limits (u 2)
  have b0 := limits (v 0)
  have b2 := limits (v 2)
  have h (i : ℕ) : clip (v i) ≤ clip (u i) + max 0 d := by
    have hh := clip_le (u i) (v i)
    rw [show v i - u i = if r = i then d else 0 by rw [step]; ring] at hh
    split at hh <;> omega
  have eq {i : ℕ} (ne : r ≠ i) : clip (v i) = clip (u i) := by
    rw [step, if_neg ne, add_zero]
  unfold level
  by_cases e0 : r = 0
  · have := h 0
    have e := eq (i := 1) (by omega)
    have e' := eq (i := 2) (by omega)
    omega
  have z := eq e0
  by_cases e1 : r = 1
  · have := h 1
    have e' := eq (i := 2) (by omega)
    omega
  have y := eq e1
  by_cases e2 : r = 2
  · have := h 2
    omega
  have := eq e2
  omega

def point (z t : ℤ) : Prop := 0 ≤ z ∧ z ≤ 3 ∧ (4*z+t)%9 = 0
def bound (z t : ℤ) : ℤ := 3*(t/9) + z%2

set_option maxHeartbeats 600000 in
theorem progress {u v : ℕ → ℤ} {z t w s : ℤ} (r : ℕ)
    (a : sorted u) (b : sorted v) (p : point z t) (q : point w s)
    (increase : t ≤ s) (prior : level u ≤ bound z t)
    (step : ∀ i, v i = u i + if r = i then z-w else 0) :
    level v ≤ bound w s := by
  obtain ⟨limit, multiple⟩ := increment u v r _ a b step
  unfold point at *
  unfold bound at *
  have cases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  have cases' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases cases with h|h|h|h <;> rcases cases' with g|g|g|g <;> omega

#print axioms progress

def long (d : ℕ) := 9*d+31
def tall (d : ℕ) := 8*long d+24
def rows (d : ℕ) := 3*d+13
def wide (d j : ℕ) := 1+long d*(5+9*j)
def amount (d j : ℕ) := 40*d+151+j*tall d

variable {d j : ℕ}

private theorem parameters (d j : ℕ) :
    wide d j%long d=1 ∧ tall d%long d=24 ∧ wide d j%9=3 := by
  have h : 24 < long d := by unfold long; omega
  constructor
  · rw [wide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [tall,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  · rw [wide,mul_add,mul_left_comm (long d) 9]
    unfold long
    omega

private theorem outside (p : Good Z W H 9 b) (m : ℕ) : count Z W m = 0 := by
  have no (i : Fin n) : W ∉ (Z i).xs := by
    intro mem
    have := axis_mem.mp (p.xL i mem)
    omega
  simp [count,no]

private theorem ordinary (p : Good Z W (tall d) 9 (long d))
    (hw : W%long d=1) (area : W*tall d=n*(9*long d)+24)
    (hx : x<W) (h : x%long d≠0) :
    count Z x 9=5 ∧ count Z x (long d)=rows d := by
  have b : 31 ≤ long d := by unfold long; omega
  have ht := (parameters d 0).2.1
  let S := missing Z W (tall d)
  have size : S.card = 24 := p.waste area
  have c : (shadow (long d) S).card ≤ 24 := card_image_le.trans size.le
  have eq : upperBlock W (tall d) (long d) = shadow (long d) S := by
    rcases p.blocks (Or.inr rfl) (by omega) with sub|sub
    · apply eq_of_subset_of_card_le sub
      rw [upperBlock,card_product,axis_card,axis_card,hw,ht]
      exact c
    · have e := (card_le_card sub).trans c
      rw [lowerBlock,card_product,axis_card,axis_card,hw,ht] at e
      have l := Nat.mul_le_mul (show 30 ≤ long d-1 by omega)
        (show 1 ≤ long d-24 by omega)
      omega
  have fill : holes S x=0 := by
    apply sum_eq_zero
    intro z hz
    have inside : (z.1%long d,z.2%long d) ∈ shadow (long d) S :=
      mem_image.mpr ⟨z,hz,rfl⟩
    rw [← eq,upperBlock,mem_product,axis_mem,hw] at inside
    exact if_neg (by intro he; rw [he] at inside; omega)
  have eqh := height p (by omega) hx
  change long d*count Z x 9 + 9*count Z x (long d) + holes S x=tall d at eqh
  rw [fill,add_zero,tall] at eqh
  have small : count Z x 9 < 9 := by
    by_contra! hi
    have large := Nat.mul_le_mul_left (long d) hi
    omega
  have ar : 4*count Z x 9 +
      9*((d+3)*count Z x 9 + count Z x (long d)) = 9*(8*d+30)+2 := by
    calc
      _ = long d*count Z x 9+9*count Z x (long d) := by unfold long; ring
      _ = _ := by rw [eqh]; unfold long; ring
  have mv : (4*count Z x 9)%9=2 := by omega
  have v : count Z x 9=5 := by
    have options : count Z x 9=0 ∨ count Z x 9=1 ∨ count Z x 9=2 ∨ count Z x 9=3 ∨
        count Z x 9=4 ∨ count Z x 9=5 ∨ count Z x 9=6 ∨ count Z x 9=7 ∨ count Z x 9=8 :=
      by omega
    rcases options with g|g|g|g|g|g|g|g|g <;> omega
  rw [v] at eqh
  refine ⟨v,?_⟩
  unfold rows
  unfold long at eqh ⊢
  omega

def flow (Z : Fin n → Box) (x i : ℕ) : ℤ :=
  ∑ y ∈ range x, if y%9=i then 5-(count Z y 9 : ℤ) else 0

private lemma flow_step (x i : ℕ) :
    flow Z (x+1) i = flow Z x i + if x%9=i then 5-(count Z x 9 : ℤ) else 0 := by
  unfold flow
  rw [sum_range_succ]

private theorem initial (Z : Fin n → Box) (m i : ℕ) (ne : i≠0) :
    phase Z 0 m i=0 := by
  unfold phase
  refine sum_eq_zero fun k _ => if_neg ?_
  intro h
  have z : (Z k).x = 0 := Nat.eq_zero_of_le_zero (axis_mem.mp h.1).1
  have := h.2.2
  rw [z,Nat.zero_mod] at this
  exact ne this.symm

private theorem flow_law (Z : Fin n → Box) (x i : ℕ) (hi : i ≤ 1) :
    flow Z x i - flow Z x (i+1) =
      (phase Z x 9 (i+1) : ℤ) + if x%9=i+1 then 5-(count Z x 9 : ℤ) else 0 := by
  induction x with
  | zero => simp [flow,initial Z 9 (i+1) (by omega)]
  | succ x ih =>
    have move := Phases.change Z x 9 (i+1)
    unfold atPhase at move
    rw [flow_step,flow_step]
    by_cases e : (x+1)%9=i+1
    · rw [if_pos e, mul_one, mul_one] at move
      rw [if_pos e,if_pos (show x%9=i by omega)]
      omega
    · rw [if_neg e, mul_zero, mul_zero] at move
      rw [if_neg e,if_neg (show x%9≠i by omega)]
      omega

private theorem flow_sorted (p : Good Z W H 9 b) (big : 2 ≤ b)
    (clean : ∀ y<W, y%b≠0 → count Z y 9=5) (hx : x≤W) :
    sorted (flow Z x) := by
  have step (i : ℕ) (hi : i ≤ 1) : flow Z x (i+1) ≤ flow Z x i := by
    have e := flow_law Z x i hi
    split at e
    · rename_i h
      by_cases top : x=W
      · subst x
        rw [outside p 9] at e
        omega
      by_cases low : x%b=0
      · cases x with
        | zero => omega
        | succ y =>
          have hy : y%b≠0 := by
            intro he
            rw [Nat.add_mod, he, Nat.mod_eq_of_lt (show 1<b by omega), zero_add,
              Nat.mod_eq_of_lt (show 1<b by omega)] at low
            contradiction
          have k := goes Z y 9
          rw [h,clean y (by omega) hy] at k
          omega
      · rw [clean x (by omega) low] at e
        omega
    · omega
  exact ⟨step 1 le_rfl,step 0 (by decide)⟩

#print axioms flow_sorted

def holesTo (S : Finset (ℕ × ℕ)) (x : ℕ) : ℤ :=
  ∑ i ∈ range x, (holes S i : ℤ)

private theorem all_holes (Z : Fin n → Box) (W H : ℕ) :
    holesTo (missing Z W H) W = (missing Z W H).card := by
  unfold holesTo holes
  simp only [Nat.cast_sum]
  rw [sum_comm]
  have l (z : ℕ × ℕ) (hz : z ∈ missing Z W H) : z.1 < W := by
    have inside := (mem_product.mp (mem_sdiff.mp hz).1).1
    simpa [board, Box.xs, axis_mem] using inside
  calc
    _ = ∑ _z ∈ missing Z W H, (1:ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      simp [apply_ite Nat.cast, sum_ite_eq, l z hz]
    _ = _ := by simp

def net (Z : Fin n → Box) (x : ℕ) : ℤ :=
  ∑ i ∈ range x, ((count Z i 9 : ℤ) - 5)

def front (Z : Fin n → Box) (b α x : ℕ) : ℤ :=
  (phase Z x b 1 : ℤ) + if x%b=1 then (α:ℤ)-count Z x b else 0

private theorem mod_next (x : ℕ) (big : 2 ≤ b) : (x+1)%b=1 ↔ x%b=0 := by
  have m := Nat.mod_lt x (show 0<b by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1<b by omega)]
  rcases lt_or_eq_of_le (show x%b+1≤b by omega) with h|h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [h,Nat.mod_self]
    omega

private theorem front_range {α : ℕ} (Z : Fin n → Box) (big : 2 ≤ b)
    (clean : ∀ y<W, y%b≠0 → count Z y b=α)
    (hw : W%b=1) (wall : count Z W b=0) (hx : x≤W) :
    0 ≤ front Z b α x ∧ front Z b α x ≤ α := by
  unfold front
  have ub := phase_le Z x b 1
  by_cases e : x%b=1
  · rw [if_pos e]
    by_cases l : x<W
    · rw [clean x l (by omega)] at ub ⊢
      omega
    · have z : x=W := by omega
      subst x
      omega
  rw [if_neg e]
  have l : x<W := lt_of_le_of_ne hx (fun he => e (by rw [he, hw]))
  by_cases r : x%b=0
  · cases x with
    | zero => rw [initial Z b 1 (by decide)]; simp
    | succ y =>
      have neq : y%b≠0 := by
        intro h
        exact e ((mod_next y big).mpr h)
      rw [stable Z e]
      have := phase_le Z y b 1
      rw [clean y (by omega) neq] at this
      omega
  rw [clean x l r] at ub
  omega

private theorem front_step {α : ℕ} (Z : Fin n → Box) (big : 2 ≤ b)
    (clean : ∀ y<W, y%b≠0 → count Z y b=α) (hx : x<W) :
    front Z b α (x+1) = front Z b α x + ((α : ℤ)-count Z x b) := by
  have e := Phases.change Z x b 1
  unfold atPhase at e
  unfold front
  simp only [mod_next x big] at e ⊢
  by_cases c : x%b=0
  · simp only [if_pos c,mul_one,if_neg (show x%b≠1 by omega)] at e ⊢
    omega
  · simp only [if_neg c,mul_zero] at e ⊢
    rw [clean x hx c]
    split <;> omega

private theorem prefix_sum (p : Good Z W (tall d) 9 (long d))
    (clean : ∀ y<W, y%long d≠0 → count Z y (long d)=rows d)
    (hx : x≤W) :
    9*front Z (long d) (rows d) x =
      (long d : ℤ)*net Z x + holesTo (missing Z W (tall d)) x := by
  have big : 31 ≤ long d := by unfold long; omega
  induction x with
  | zero => simp [front,initial Z (long d) 1 (by decide),net,holesTo]
  | succ x ih =>
    have old := ih (by omega)
    have step := front_step Z (by omega) clean (show x<W by omega)
    have h := height p (by omega) (show x<W by omega)
    have eq : (long d:ℤ)*count Z x 9+9*count Z x (long d)+
        holes (missing Z W (tall d)) x = (tall d:ℤ) := by exact_mod_cast h
    have ht : (tall d:ℤ) = 5*(long d:ℤ)+9*(rows d:ℤ) := by
      unfold tall rows long
      push_cast
      ring
    rw [step]
    unfold net holesTo at old ⊢
    rw [sum_range_succ, sum_range_succ]
    linear_combination old - eq - ht

private lemma locate (d : ℕ) (t z u : ℤ) (ht : 0≤t) (lt : t≤24)
    (lo : 0≤u) (hi : u≤rows d)
    (eq : 9*u=(long d : ℤ)*z+t) : point z t := by
  have big : 31 ≤ (long d : ℤ) := by unfold long; push_cast; omega
  have sz : 9*(rows d:ℤ) = 3*(long d:ℤ)+24 := by
    unfold rows long
    push_cast
    omega
  refine ⟨?_,?_,?_⟩
  · by_contra! neg
    have h := mul_le_mul_of_nonneg_left (show z≤-1 by omega)
      (show 0≤(long d:ℤ) by omega)
    omega
  · by_contra! excess
    have h := mul_le_mul_of_nonneg_left (show 4≤z by omega)
      (show 0≤(long d:ℤ) by omega)
    omega
  · unfold long at eq
    push_cast at eq
    ring_nf at eq
    omega

private theorem final_level (p : Good Z W H 9 b)
    (hw : W%9=3) (endZ : net Z W=3) :
    level (flow Z W)=9 := by
  have e : axis 0 W = range W := by ext; simp [axis_mem]
  have total' : 9*(total Z 9:ℤ) = 5*(W:ℤ)+3 := by
    have h := total_hits p
    rw [e] at h
    unfold net at endZ
    rw [sum_sub_distrib, ← Nat.cast_sum,h,sum_const,card_range,nsmul_eq_mul] at endZ
    push_cast at endZ
    omega
  have one (i : ℕ) (hi : i<3) : flow Z W i=3 := by
    have bound : i < 9 := by omega
    have h : ∑ y ∈ res 9 i (axis 0 W), count Z y 9 = total Z 9 :=
      p.count_total bound
    have eq : flow Z W i =
        ∑ y ∈ res 9 i (axis 0 W), (5-(count Z y 9:ℤ)) := by
      rw [flow,e,res,sum_filter]
    rw [eq,sum_sub_distrib,← Nat.cast_sum,h,sum_const,nsmul_eq_mul]
    have c := residue_count bound W
    rw [hw,if_pos hi] at c
    omega
  unfold level
  rw [one 0 (by decide),one 1 (by decide),one 2 (by decide)]
  decide

private theorem impossible (p : Good Z W (tall d) 9 (long d))
    (hw : W%long d=1) (w : W%9=3) (area : W*tall d=n*(9*long d)+24) :
    False := by
  let S := missing Z W (tall d)
  have big : 31 ≤ long d := by unfold long; omega
  have fin : holesTo S W = 24 := by rw [all_holes,p.waste area]; norm_num
  have cv : ∀ y<W, y%long d ≠ 0 → count Z y 9=5 :=
    fun _ y hy => (ordinary p hw area y hy).1
  have ch : ∀ y<W, y%long d ≠ 0 → count Z y (long d)=rows d :=
    fun _ y hy => (ordinary p hw area y hy).2
  have rank (x : ℕ) (hx : x ≤ W) : point (net Z x) (holesTo S x) := by
    have le : holesTo S x ≤ holesTo S W :=
      sum_le_sum_of_subset_of_nonneg (range_mono hx) (by intros; positivity)
    have nonneg : 0 ≤ holesTo S x := sum_nonneg (fun i _ => by positivity)
    have rng := front_range Z (by omega) ch hw (outside p _) hx
    exact locate d _ _ _ nonneg (le.trans_eq fin) rng.1 rng.2 (prefix_sum p ch hx)
  have endZ : net Z W = 3 := by
    have h := rank W le_rfl
    rw [fin] at h
    unfold point at h
    omega
  have lim (x : ℕ) (hx : x ≤ W) :
      level (flow Z x) ≤ bound (net Z x) (holesTo S x) := by
    induction x with
    | zero => simp [level,clip,flow,bound,net,holesTo]
    | succ x ih =>
      have l : x≤W := by omega
      exact progress (x%9) (flow_sorted p (by omega) cv l)
        (flow_sorted p (by omega) cv hx) (rank x l) (rank (x+1) hx)
        (by unfold holesTo; rw [sum_range_succ]; omega) (ih l) (by
          intro i
          rw [flow_step]
          have eq : net Z x - net Z (x+1) = 5 - (count Z x 9:ℤ) := by
            unfold net
            rw [sum_range_succ]
            ring
          rw [eq])
  have h := lim W le_rfl
  rw [final_level p w endZ,endZ,fin] at h
  exact (by decide : ¬ (9:ℤ) ≤ bound 3 24) h

theorem exclude (d j : ℕ) :
    ¬ RealPacks (wide d j) (tall d) 9 (long d) (amount d j+1) := by
  intro pack
  obtain ⟨Z,p⟩ := integer_boxes pack
  obtain ⟨a,_,b⟩ := parameters d j
  exact impossible p a b (by unfold wide amount tall long; ring)

private def ht (b x y c r : ℕ) : Box := ⟨x,y,b*c,9*r⟩
private def vt (b x y c r : ℕ) : Box := ⟨x,y,9*c,b*r⟩

private lemma ah (b x y c r : ℕ) : Aligned 9 b (ht b x y c r) :=
  .inr ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
private lemma av (b x y c r : ℕ) : Aligned 9 b (vt b x y c r) :=
  .inl ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

private def base (d : ℕ) :=
  let b := long d
  [ht b 0 0 3 (8*d+28), ht b (3*b) 0 2 (3*d+11),
   vt b (3*b) (9*(3*d+11)) (2*d+7) 5, ht b 0 (8*b+6) 5 2]

set_option maxHeartbeats 1300000 in
private theorem lower (d j : ℕ) :
    RealPacks (wide d j) (tall d) 9 (long d) (amount d j) := by
  have al : ∀ x ∈ base d, Aligned 9 (long d) x := by simp [base,ah,av]
  have ft : ∀ x ∈ base d, Within (1+long d*5) (tall d) x := by
    simp [base,Within,ht,vt,tall,long]
    all_goals omega
  have sep : (base d).Pairwise Apart := by
    simp [base,List.pairwise_cons,Apart,ht,vt,long]
    all_goals omega
  let wide' := j*(9*long d)
  let l : Box := ⟨0,0,wide',9*(3*d+13)⟩
  let v : Box := ⟨0,0,wide',long d*5⟩
  have a : Aligned 9 (long d) l :=
    .inr ⟨dvd_mul_of_dvd_right (dvd_mul_left _ _) _,dvd_mul_right _ _⟩
  have b : Aligned 9 (long d) v :=
    .inl ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _,dvd_mul_right _ _⟩
  have aa : Within wide' (9*(3*d+13)) l := by simp [l,Within]
  have bb : Within wide' (long d*5) v := by simp [v,Within]
  have high : 9*(3*d+13)+long d*5=tall d := by unfold tall long; omega
  have ext := (one l a aa).above (one v b bb)
  rw [high] at ext
  have r' := (list_cert _ al ft sep).next ext
  have cnt : ((base d).map Weight).sum+(l.w*l.h+v.w*v.h)=amount d j*(9*long d) := by
    simp only [base,ht,vt,l,v,Weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      amount,tall,wide',long]
    ring
  rw [cnt] at r'
  rw [show 1+long d*5+wide'=wide d j by unfold wide wide'; ring] at r'
  exact r'.sound (by decide) (by unfold long; omega)

theorem sharp (d j n : ℕ) :
    RealPacks (wide d j) (tall d) 9 (long d) n ↔ n ≤ amount d j := by
  refine ⟨fun pack => ?_, fun h => restrict (lower d j) h⟩
  by_contra! bad
  exact exclude d j (restrict pack (by omega))

theorem original (A B a b n d j g : ℕ) (hg : 0<g) (da : g ∣ a) (db : g ∣ b)
    (w : A/g=wide d j) (h : B/g=tall d) (x : a/g=9) (y : b/g=long d) :
    RealPacks A B a b n ↔ n≤amount d j := by
  rw [normalize_factor hg da db,w,h,x,y]
  exact sharp d j n

#print axioms exclude
#print axioms sharp
#print axioms original


end PalletLoading.OrderedColumns
