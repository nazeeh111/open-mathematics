import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact unit steps inside a 5 by 2 rectangle.  This is a list-colouring
obstruction. The labels available at a point depend on its position.
-/
noncomputable section
namespace PlaneSix.Slots

def origin (i : ℤ) : ℝ := (3:ℝ)/4 * ((i / 2 : ℤ) : ℝ) - ((i % 2 : ℤ) : ℝ)/4
def paint (i k : ℤ) : ℤ := k % 3 + 3 * (i % 2)

def slot (w h x y : ℝ) (c : ℤ) : Prop :=
  ∃ i k : ℤ, (i:ℝ)*w-h ≤ x ∧ x ≤ ((i:ℝ)+1)*w+h ∧
    origin i + (k:ℝ)/2 ≤ y ∧ y ≤ origin i + ((k:ℝ)+1)/2 ∧ c = paint i k

def inside (x y : ℝ) : Prop := -5/2 ≤ x ∧ x ≤ 5/2 ∧ 0 ≤ y ∧ y ≤ 2

def prescribed (w h : ℝ) (f : ℝ → ℝ → ℤ) : Prop :=
  ∀ x y : ℝ, inside x y → slot w h x y (f x y)

def badPair (f : ℝ → ℝ → ℤ) : Prop :=
  ∃ x y u v : ℝ, inside x y ∧ inside u v ∧
    (u-x)^2 + (v-y)^2 = 1 ∧ f x y = f u v

lemma row_unique {k p : ℤ} {y r : ℝ}
    (a : r + (k:ℝ)/2 ≤ y) (b : y ≤ r + ((k:ℝ)+1)/2)
    (s : r + (p:ℝ)/2 < y) (t : y < r + ((p:ℝ)+1)/2) :
    k = p := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hg
  · have h : k+1 ≤ p := hl
    have hh : (k:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast h
    linarith
  · have h : p+1 ≤ k := hg
    have hh : (p:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
    linarith

lemma pair {w h x y : ℝ} {c : ℤ} (s : slot w h x y c)
    (hw : 0 < w) (j p q : ℤ)
    (a : (j:ℝ)*w+h < x) (b : x < ((j:ℝ)+2)*w-h)
    (p0 : origin j + (p:ℝ)/2 < y) (p1 : y < origin j + ((p:ℝ)+1)/2)
    (q0 : origin (j+1) + (q:ℝ)/2 < y) (q1 : y < origin (j+1) + ((q:ℝ)+1)/2) :
    (c = paint j p ∧ x ≤ ((j:ℝ)+1)*w+h) ∨
    (c = paint (j+1) q ∧ ((j:ℝ)+1)*w-h ≤ x) := by
  obtain ⟨i,k,u,v,r,t,hc⟩ := s
  have m : j ≤ i := by
    by_contra! hn
    have e : i + 1 ≤ j := hn
    have f : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast e
    linarith [mul_le_mul_of_nonneg_right f hw.le]
  have n : i ≤ j+1 := by
    by_contra! hn
    have e : j + 2 ≤ i := by omega
    have f : (j:ℝ)+2 ≤ (i:ℝ) := by exact_mod_cast e
    linarith [mul_le_mul_of_nonneg_right f hw.le]
  have hj : i=j ∨ i=j+1 := by omega
  rcases hj with e|e
  · subst i
    rw [row_unique r t p0 p1] at hc
    exact Or.inl ⟨hc,v⟩
  · subst i
    rw [row_unique r t q0 q1] at hc
    push_cast at u
    exact Or.inr ⟨hc,u⟩

def y0 : ℝ := 1/2000
def y1 : ℝ := 999/2000
def y2 : ℝ := 1499/2000
def y3 : ℝ := 9/8
def y4 : ℝ := 3001/2000
def y5 : ℝ := 501/2000


lemma first {w h x : ℝ} {c : ℤ} (s : slot w h x y0 c)
    (hw : 0 < w) (l : -w+h < x) (r : x < w-h) :
    (c=5 ∧ x ≤ h) ∨ (c=0 ∧ -h ≤ x) := by
  have H := pair s hw (-1) (2) (0) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y0]) (by norm_num [origin,y0])
    (by norm_num [origin,y0]) (by norm_num [origin,y0])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

lemma last {w h x : ℝ} {c : ℤ} (s : slot w h x y4 c)
    (hw : 0 < w) (l : -w+h < x) (r : x < w-h) :
    (c=5 ∧ x ≤ h) ∨ (c=0 ∧ -h ≤ x) := by
  have H := pair s hw (-1) (5) (3) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y4]) (by norm_num [origin,y4])
    (by norm_num [origin,y4]) (by norm_num [origin,y4])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

lemma r1 {w h x : ℝ} {c : ℤ} (s : slot w h x y1 c)
    (hw : 0 < w) (l : h < x) (r : x < 2*w-h) :
    (c=0 ∧ x ≤ w+h) ∨ (c=4 ∧ w-h ≤ x) := by
  have H := pair s hw (0) (0) (1) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y1]) (by norm_num [origin,y1])
    (by norm_num [origin,y1]) (by norm_num [origin,y1])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

lemma r2 {w h x : ℝ} {c : ℤ} (s : slot w h x y2 c)
    (hw : 0 < w) (l : w+h < x) (r : x < 3*w-h) :
    (c=4 ∧ x ≤ 2*w+h) ∨ (c=2 ∧ 2*w-h ≤ x) := by
  have H := pair s hw (1) (1) (-1) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y2]) (by norm_num [origin,y2])
    (by norm_num [origin,y2]) (by norm_num [origin,y2])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

lemma r3 {w h x : ℝ} {c : ℤ} (s : slot w h x y3 c)
    (hw : 0 < w) (l : h < x) (r : x < 2*w-h) :
    (c=2 ∧ x ≤ w+h) ∨ (c=5 ∧ w-h ≤ x) := by
  have H := pair s hw (0) (2) (2) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y3]) (by norm_num [origin,y3])
    (by norm_num [origin,y3]) (by norm_num [origin,y3])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

lemma l1 {w h x : ℝ} {c : ℤ} (s : slot w h x y3 c)
    (hw : 0 < w) (l : -2*w+h < x) (r : x < -h) :
    (c=0 ∧ x ≤ -w+h) ∨ (c=4 ∧ -w-h ≤ x) := by
  have H := pair s hw (-2) (3) (4) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y3]) (by norm_num [origin,y3])
    (by norm_num [origin,y3]) (by norm_num [origin,y3])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

lemma l2 {w h x : ℝ} {c : ℤ} (s : slot w h x y2 c)
    (hw : 0 < w) (l : -3*w+h < x) (r : x < -w-h) :
    (c=4 ∧ x ≤ -2*w+h) ∨ (c=2 ∧ -2*w-h ≤ x) := by
  have H := pair s hw (-3) (4) (2) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y2]) (by norm_num [origin,y2])
    (by norm_num [origin,y2]) (by norm_num [origin,y2])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

lemma l3 {w h x : ℝ} {c : ℤ} (s : slot w h x y5 c)
    (hw : 0 < w) (l : -2*w+h < x) (r : x < -h) :
    (c=2 ∧ x ≤ -w+h) ∨ (c=5 ∧ -w-h ≤ x) := by
  have H := pair s hw (-2) (2) (2) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [origin,y5]) (by norm_num [origin,y5])
    (by norm_num [origin,y5]) (by norm_num [origin,y5])
  norm_num [paint] at H
  rcases H with ⟨hc,hx⟩|⟨hc,hx⟩
  · exact Or.inl ⟨hc, by linarith⟩
  · exact Or.inr ⟨hc, by linarith⟩

/-- Three horizontal lengths giving four links in each path. -/
def a : ℝ := Real.sqrt (1-(499/1000:ℝ)^2)
def b : ℝ := Real.sqrt (1-(1/4:ℝ)^2)
def c : ℝ := Real.sqrt (1-(751/2000:ℝ)^2)
def drift : ℝ := 2*c-a-b

lemma a_sq : a^2 = 1-(499/1000:ℝ)^2 := by
  unfold a
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 - (499/1000:ℝ)^2)]

lemma b_sq : b^2 = 1-(1/4:ℝ)^2 := by
  unfold b
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 - (1/4:ℝ)^2)]

lemma c_sq : c^2 = 1-(751/2000:ℝ)^2 := by
  unfold c
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 - (751/2000:ℝ)^2)]

lemma bounds :
    86660/100000 < a ∧ a < 86661/100000 ∧ 96824/100000 < b ∧ b < 96825/100000 ∧
    92682/100000 < c ∧ c < 92683/100000 := by
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith [a_sq]
  · nlinarith [a_sq]
  · nlinarith [b_sq]
  · nlinarith [b_sq]
  · nlinarith [c_sq]
  · nlinarith [c_sq]

lemma drift_bounds : 187/10000 < drift ∧ drift < 19/1000 := by
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := bounds
  unfold drift
  constructor <;> linarith

structure Range (w h : ℝ) : Prop where
  w₀ : 9/10 ≤ w
  w₁ : w ≤ 1
  h₀ : 0 ≤ h
  h₁ : h ≤ 4331/10000
  gap : 484/1000 ≤ w-h

lemma neq {f : ℝ → ℝ → ℤ} (good : ¬ badPair f) {x y u v : ℝ} (p : inside x y)
    (q : inside u v) (d : (u-x)^2+(v-y)^2=1) : f x y ≠ f u v :=
  fun h => good ⟨x,y,u,v,p,q,d,h⟩

set_option maxHeartbeats 1200000 in
lemma up {f : ℝ → ℝ → ℤ} {w h x : ℝ} (limits : Range w h)
    (mem : prescribed w h f) (good : ¬ badPair f) (lo : -h ≤ x)
    (hi : x ≤ 434/1000) (start : f x y0 = 0) :
    f (x-drift) y4 = 0 ∧ -h ≤ x-drift := by
  obtain ⟨w₀,w₁,h₀,h₁,gap⟩ := limits
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := bounds
  obtain ⟨d₁,d₂⟩ := drift_bounds
  have wp : 0 < w := by linarith
  have p : inside x y0 := by unfold inside y0; constructor <;> [linarith; exact ⟨by linarith,by norm_num,by norm_num⟩]
  have q : inside (x+a) y1 := by unfold inside y1; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have r : inside (x+a+b) y2 := by unfold inside y2; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have s : inside (x+a+b-c) y3 := by unfold inside y3; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have t : inside (x-drift) y4 := by unfold inside y4; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have d0 := neq good p q (by unfold y1 y0; linarith only [a_sq])
  have d1 := neq good q r (by unfold y1 y2; linarith only [b_sq])
  have d2 := neq good r s (by unfold y2 y3; linarith only [c_sq])
  have d3 := neq good s t (by unfold y3 y4 drift; linarith only [c_sq])
  rcases r1 (mem _ _ q) wp (by linarith) (by linarith) with u|u
  · exact False.elim (d0 (start.trans u.1.symm))
  rcases r2 (mem _ _ r) wp (by linarith [u.2]) (by linarith) with v|v
  · exact False.elim (d1 (u.1.trans v.1.symm))
  rcases r3 (mem _ _ s) wp (by linarith [v.2]) (by linarith) with z|z
  · exact False.elim (d2 (v.1.trans z.1.symm))
  rcases last (mem _ _ t) wp (by linarith) (by linarith) with e|e
  · exact False.elim (d3 (z.1.trans e.1.symm))
  · exact e

set_option maxHeartbeats 1200000 in
lemma down {f : ℝ → ℝ → ℤ} {w h x : ℝ} (limits : Range w h)
    (mem : prescribed w h f) (good : ¬ badPair f) (lo : -h ≤ x)
    (hi : x ≤ 416/1000) (start : f x y4 = 0) :
    f (x-drift) y0 = 0 ∧ -h ≤ x-drift := by
  obtain ⟨w₀,w₁,h₀,h₁,gap⟩ := limits
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := bounds
  obtain ⟨d₁,d₂⟩ := drift_bounds
  have wp : 0 < w := by linarith
  have p : inside x y4 := by unfold inside y4; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have q : inside (x-c) y3 := by unfold inside y3; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have r : inside (x-c-c) y2 := by unfold inside y2; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have s : inside (x-c-c+a) y5 := by unfold inside y5; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have t : inside (x-drift) y0 := by unfold inside y0; exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩
  have d0 := neq good p q (by unfold y3 y4; linarith only [c_sq])
  have d1 := neq good q r (by unfold y2 y3; linarith only [c_sq])
  have d2 := neq good r s (by unfold y2 y5; linarith only [a_sq])
  have d3 := neq good s t (by unfold y0 y5 drift; linarith only [b_sq])
  rcases l1 (mem _ _ q) wp (by linarith) (by linarith) with u|u
  · exact False.elim (d0 (start.trans u.1.symm))
  rcases l2 (mem _ _ r) wp (by linarith) (by linarith) with v|v
  · exact False.elim (d1 (u.1.trans v.1.symm))
  rcases l3 (mem _ _ s) wp (by linarith [v.2]) (by linarith) with z|z
  · exact False.elim (d2 (v.1.trans z.1.symm))
  rcases first (mem _ _ t) wp (by linarith) (by linarith) with e|e
  · exact False.elim (d3 (z.1.trans e.1.symm))
  · exact e

/-- No restrictions on the function beyond the labels allowed in the rectangle. -/
theorem forced {f : ℝ → ℝ → ℤ} {w h : ℝ}
    (limits : Range w h) (mem : prescribed w h f) : badPair f := by
  by_contra good
  have h₁ := limits.h₁
  have gap := limits.gap
  have w₀ := limits.w₀
  have d₁ := drift_bounds.1
  have walk : ∀ n : ℕ, ∃ x : ℝ, f x y0 = 0 ∧ -h ≤ x ∧ x = 434/1000-2*(n:ℝ)*drift := by
    intro n
    induction n with
    | zero =>
      have p : inside (434/1000) y0 := by unfold inside y0; norm_num
      rcases first (mem _ _ p) (by linarith) (by linarith) (by linarith) with e|e
      · exfalso; linarith [e.2]
      · exact ⟨_,e.1,e.2,by norm_num⟩
    | succ n ih =>
      obtain ⟨x,f0,lo,x0⟩ := ih
      have hpos : 0 ≤ (n:ℝ)*drift :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hi : x ≤ 434/1000 := by linarith
      obtain ⟨f4,lo4⟩ := up limits mem good lo hi f0
      obtain ⟨f1,lo1⟩ := down limits mem good lo4 (by linarith) f4
      exact ⟨_,f1,lo1,by push_cast; linarith⟩
  obtain ⟨x,f0,lo,x0⟩ := walk 23
  norm_num at x0
  obtain ⟨_,impossible⟩ := up limits mem good lo (by linarith) f0
  linarith

end PlaneSix.Slots
