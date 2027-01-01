import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
An elementary verification of the classical seven-colour construction
on all real coordinate pairs. The lattice spacing is 4/5. The proof
works for any choice of a sufficiently close centre, including ties.
-/
noncomputable section
namespace PlaneSix.Triangular

def q (s t : ℝ) : ℝ := s^2+s*t+t^2

/-- Squared distances to the three vertices of an elementary triangle. -/
lemma triangle (s t : ℝ) (hs : 0≤s) (ht : 0≤t) (h : s+t≤1) :
    q s t ≤ 1/3 ∨ q (s-1) t ≤ 1/3 ∨ q s (t-1) ≤ 1/3 := by
  have upper : (1-s-t) * q s t + s * q (s-1) t + t * q s (t-1) ≤ 1/3 := by
    unfold q
    nlinarith [sq_nonneg (s-t), sq_nonneg (1-2*s-t), sq_nonneg (1-s-2*t)]
  by_contra! hn
  obtain ⟨ha,hb,hc⟩ := hn
  let m := min (q s t) (min (q (s-1) t) (q s (t-1)))
  have hl : 1/3 < m := lt_min ha (lt_min hb hc)
  have h1 : m ≤ q s t := min_le_left _ _
  have h2 : m ≤ q (s-1) t := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : m ≤ q s (t-1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hx := mul_le_mul_of_nonneg_left h1 (show 0≤1-s-t by linarith)
  have hy := mul_le_mul_of_nonneg_left h2 hs
  have hz := mul_le_mul_of_nonneg_left h3 ht
  linarith only [upper,hx,hy,hz,hl]

lemma cell (s t : ℝ) (hs : 0≤s) (ht : 0≤t) (hs' : s≤1) (ht' : t≤1) :
    ∃ i j : ℤ, q (s-i) (t-j) ≤ 1/3 := by
  by_cases h : s+t ≤ 1
  · rcases triangle s t hs ht h with a | a | a
    · exact ⟨0,0,by simpa using a⟩
    · exact ⟨1,0,by simpa using a⟩
    · exact ⟨0,1,by simpa using a⟩
  · rcases triangle (1-s) (1-t) (by linarith) (by linarith) (by linarith) with a | a | a
    · refine ⟨1,1,?_⟩
      norm_num only [Int.cast_one]
      unfold q at a ⊢
      linarith only [a]
    · refine ⟨0,1,?_⟩
      norm_num only [Int.cast_zero, Int.cast_one]
      unfold q at a ⊢
      linarith only [a]
    · refine ⟨1,0,?_⟩
      norm_num only [Int.cast_zero, Int.cast_one]
      unfold q at a ⊢
      linarith only [a]

lemma close_cell (s t : ℝ) : ∃ m n : ℤ, q (s-m) (t-n) ≤ 1/3 := by
  obtain ⟨i,j,h⟩ := cell (s-⌊s⌋) (t-⌊t⌋)
    (sub_nonneg.mpr (Int.floor_le s)) (sub_nonneg.mpr (Int.floor_le t))
    (by linarith [Int.lt_floor_add_one s]) (by linarith [Int.lt_floor_add_one t])
  refine ⟨⌊s⌋+i,⌊t⌋+j,?_⟩
  rw [Int.cast_add, Int.cast_add, ← sub_sub, ← sub_sub]
  exact h

abbrev Point := ℝ × ℝ
abbrev Site := ℤ × ℤ
def X (p : Site) : ℝ := (4/5:ℝ)*(p.1+(p.2:ℝ)/2)
def Y (p : Site) : ℝ := (2/5:ℝ)*Real.sqrt 3*p.2
def near (z : Point) (p : Site) : Prop := (z.1-X p)^2+(z.2-Y p)^2 ≤ 16/75
def edge (z w : Point) : Prop := (z.1-w.1)^2+(z.2-w.2)^2 = 1

theorem cover (z : Point) : ∃ p : Site, near z p := by
  let t := 5*z.2*Real.sqrt 3/6
  let s := 5*z.1/4-t/2
  have hx : z.1 = 4/5*(s+t/2) := by dsimp [s]; ring
  have h3 : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)
  have hy : z.2 = 2/5*Real.sqrt 3*t := by
    dsimp [t]
    linear_combination -(z.2/3)*h3
  obtain ⟨m,n,h⟩ := close_cell s t
  refine ⟨(m,n),?_⟩
  have e : (z.1-X (m,n))^2+(z.2-Y (m,n))^2 = 16/25*q (s-m) (t-n) := by
    rw [hx,hy]
    dsimp only [X,Y,q]
    linear_combination (4/25)*(t-n)^2*h3
  unfold near
  rw [e]
  linarith

def colour (p : Site) : Fin 7 :=
  ⟨((p.1+3*p.2)%7).toNat,by omega⟩

lemma norm_lower (a b : ℤ) (h : a≠0 ∨ b≠0) (z : ℤ) (hz : a+3*b=7*z) :
    7 ≤ a^2+a*b+b^2 := by
  have pos : 0<a^2+a*b+b^2 := by
    rcases h with ha|hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (a+b), sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (a+b), sq_nonneg a]
  have div : a^2+a*b+b^2 = 7*(z*(a+5*b)-a*b-2*b^2) := by
    linear_combination (a+5*b)*hz
  omega

lemma separated (p r : Site) (hn : p ≠ r) (h : colour p = colour r) :
    112/25 ≤ (X p-X r)^2+(Y p-Y r)^2 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨u,v⟩ := r
  have eq := congrArg Fin.val h
  dsimp [colour] at eq
  have pos : a-u≠0 ∨ b-v≠0 := by
    simp only [ne_eq, Prod.mk.injEq] at hn
    omega
  have low := norm_lower (a-u) (b-v) pos ((a+3*b)/7-(u+3*v)/7) (by omega)
  have hl : (7:ℝ) ≤ ((a:ℝ)-u)^2+((a:ℝ)-u)*(b-v)+((b:ℝ)-v)^2 := by exact_mod_cast low
  have h3 : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)
  have e : (X (a,b)-X (u,v))^2+(Y (a,b)-Y (u,v))^2 =
      16/25*q ((a:ℝ)-u) ((b:ℝ)-v) := by
    dsimp [X,Y,q]
    linear_combination (4/25)*((b:ℝ)-v)^2*h3
  rw [e]
  unfold q
  linarith

lemma scalar (x y a b : ℝ) :
    (a-b)^2 ≤ 2*(x-y)^2 + 4*(x-a)^2 + 4*(y-b)^2 := by
  nlinarith [sq_nonneg (2*(x-y)-(a-b)), sq_nonneg ((x-a)+(y-b))]

lemma proper {x y : Point} {p r : Site} (hx : near x p) (hy : near y r) (he : edge x y) :
    colour p ≠ colour r := by
  unfold near at hx hy
  unfold edge at he
  intro eq
  by_cases hs : p=r
  · subst r
    nlinarith [sq_nonneg (x.1+y.1-2*X p),sq_nonneg (x.2+y.2-2*Y p)]
  · linarith only [hx,hy,he,separated p r hs eq,
      scalar x.1 y.1 (X p) (X r),scalar x.2 y.2 (Y p) (Y r)]

theorem seven : ∃ c : Point → Fin 7, ∀ x y, edge x y → c x ≠ c y := by
  choose f hf using cover
  exact ⟨fun z => colour (f z), fun x y e => proper (hf x) (hf y) e⟩

end PlaneSix.Triangular
