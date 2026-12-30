import SupportPeak
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Field.Basic

/-! Small representatives of rational points for tests with bounded
integer coefficients. A weak or strict linear inequality that holds at
the input point must still hold at the representative. The construction
keeps the inequalities on a boundary as well as in the open regions. -/

namespace PalletLoading.Support.Rays
open Finset

def Keeps (x y : ℤ) : Prop := (0≤x → 0≤y) ∧ (0<x → 0<y)

def Bounded (B a : ℤ) : Prop := -B≤a ∧ a≤B

variable {x B D : ℤ}

/-- In a lower bound a*x+f≥0 the new threshold is -g/a. Choose the
largest such threshold. If its original constraint is strict, move a
small step to the right. The determinant hypothesis ensures no upper
bound is crossed in the process. -/
private theorem lift (R : ℤ → ℤ → ℤ → Prop) (hx : 0≤x)
    (start : R 1 0 0)
    (bounds : ∀ a f g, R a f g → Bounded B a ∧ Bounded D g)
    (order : ∀ a f g b y u, R a f g → R b y u → Keeps (a*y-b*f) (a*u-b*g)) :
    ∃ r t : ℤ, 0≤r ∧ r≤D*(B+1)+1 ∧ 0<t ∧ t≤B*(B+1) ∧
      ∀ b y u, R b y u → Keeps (b*x+y) (b*r+u*t) := by
  classical
  let L := (Icc (1:ℤ) B ×ˢ Icc (-D) D).filter (fun p : ℤ × ℤ =>
    ∃ f, R p.1 f p.2 ∧ 0≤p.1*x+f)
  have mem {b y u : ℤ} (h : R b y u) (hb : 0<b) (e : 0≤b*x+y) : (b,u) ∈ L :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hb,(bounds _ _ _ h).1.2⟩,
      mem_Icc.mpr (bounds _ _ _ h).2⟩,y,h,e⟩
  have ne : L.Nonempty := ⟨(1,0),mem start (by decide) (by simpa using hx)⟩
  obtain ⟨⟨a,g⟩,ha,best⟩ := exists_min_image L (fun p => (p.2:ℝ)/p.1) ne
  obtain ⟨hmem,f,h,active⟩ := mem_filter.mp ha
  change R a f g at h
  change 0≤a*x+f at active
  have pos : 0<a := (mem_Icc.mp (mem_product.mp hmem).1).1
  obtain ⟨⟨_,ab⟩,⟨gl,gu⟩⟩ := bounds _ _ _ h
  let ε : ℤ := if 0<a*x+f then 1 else 0
  let r := -g*(B+1)+ε
  let t := a*(B+1)
  have step : 0<B+1 := by omega
  have preserve (b y u : ℤ) (z : R b y u) (val : 0≤b*x+y) :
      0≤b*r+u*t ∧ (0<b*x+y → 0<b*r+u*t) := by
    have cmp := order a f g b y u h z
    have lower : 0≤a*u-b*g := by
      by_cases bp : 0<b
      · have op := best (b,u) (mem z bp val)
        change (g:ℝ)/a ≤ (u:ℝ)/b at op
        have mul := (div_le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)<a)
          (by exact_mod_cast bp : (0:ℝ)<b)).mp op
        have bound : g*b≤u*a := by exact_mod_cast mul
        linarith only [bound]
      · apply cmp.1
        have e := mul_nonneg pos.le val
        have d := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt bp) active
        linarith only [e,d]
    have identity : b*r+u*t=(a*u-b*g)*(B+1)+b*ε := by
      unfold r t
      ring
    rw [identity]
    by_cases far : 0<a*u-b*g
    · have large := mul_le_mul_of_nonneg_right (show 1≤a*u-b*g by omega) step.le
      have small := (bounds b y u z).1.1
      have ep : ε=0 ∨ ε=1 := by unfold ε; split <;> simp
      have gain : 0<(a*u-b*g)*(B+1)+b*ε := by
        rcases ep with e|e <;> rw [e] <;> simp only [mul_zero,mul_one] <;> omega
      exact ⟨gain.le,fun _ => gain⟩
    · have eq : a*u-b*g=0 := by omega
      have cmp' : a*y-b*f≤0 := le_of_not_gt (fun p => far (cmp.2 p))
      have small := mul_nonneg pos.le val
      rw [eq,zero_mul,zero_add]
      by_cases hit : 0<a*x+f
      · have bp : 0≤b := by
          by_contra bad
          have e := mul_neg_of_neg_of_pos (lt_of_not_ge bad) hit
          linarith only [e,small,cmp']
        rw [show ε=1 from if_pos hit,mul_one]
        refine ⟨bp,?_⟩
        intro strict
        by_contra bad
        have z0 : b=0 := by omega
        rw [z0,zero_mul,zero_add] at strict
        rw [z0,zero_mul,sub_zero] at cmp'
        exact (not_lt_of_ge cmp') (mul_pos pos strict)
      · rw [show ε=0 from if_neg hit,mul_zero]
        refine ⟨le_rfl,?_⟩
        intro strict
        have boom := mul_pos pos strict
        have z0 : a*x+f=0 := by omega
        have eq0 : b*(a*x+f)=0 := by rw [z0,mul_zero]
        linarith only [boom,eq0,cmp']
  have bound (b y u : ℤ) (z : R b y u) : Keeps (b*x+y) (b*r+u*t) :=
    ⟨fun e => (preserve b y u z e).1,fun e => (preserve b y u z e.le).2 e⟩
  have r0 := (bound 1 0 0 start).1 (by simpa using hx)
  have e : ε≤1 := by unfold ε; split <;> omega
  have c := mul_le_mul_of_nonneg_right (show -g≤D by omega) step.le
  refine ⟨r,t,by simpa using r0,?_,mul_pos pos step,
    mul_le_mul_of_nonneg_right ab step.le,bound⟩
  unfold r
  omega

/-- Replace a single ratio y/m first. -/
private theorem one {y m : ℤ} (hB : 1≤B) (hy : 0≤y) (hm : 0<m) :
    ∃ Y M : ℤ, 0≤Y ∧ Y≤B*(B+1)+1 ∧ 0<M ∧ M≤B*(B+1) ∧
      ∀ a b : ℤ, Bounded B a → Bounded B b → Keeps (a*y+b*m) (a*Y+b*M) := by
  let R (a f b : ℤ) := Bounded B a ∧ Bounded B b ∧ f=b*m
  have start : R 1 0 0 := by unfold R Bounded; rw [zero_mul]; omega
  have order (a f b c g d : ℤ) (h : R a f b) (k : R c g d) :
      Keeps (a*g-c*f) (a*d-c*b) := by
    rw [h.2.2,k.2.2,show a*(d*m)-c*(b*m)=(a*d-c*b)*m by ring]
    exact ⟨fun x => nonneg_of_mul_nonneg_left x hm,
      fun x => pos_of_mul_pos_left x hm.le⟩
  obtain ⟨Y,M,p,q,r,s,t⟩ := lift R hy start
    (B:=B) (D:=B) (fun _ _ _ h => ⟨h.1,h.2.1⟩) order
  exact ⟨Y,M,p,q,r,s,fun a b ha hb => t a (b*m) b ⟨ha,hb,rfl⟩⟩

/-- Absolute values are bounded by products and sums. -/
private theorem prod {u v : ℤ} (h : Bounded B u) (k : Bounded D v) :
    Bounded (B*D) (u*v) := by
  rw [Bounded,← abs_le,abs_mul]
  exact mul_le_mul (abs_le.mpr h) (abs_le.mpr k) (abs_nonneg _) ((abs_nonneg _).trans (abs_le.mpr h))

private theorem det {a b c d : ℤ} (ha : Bounded B a) (hb : Bounded B b)
    (hc : Bounded B c) (hd : Bounded B d) : Bounded (2*(B*B)) (a*b-c*d) := by
  obtain ⟨p,q⟩ := prod ha hb
  obtain ⟨r,s⟩ := prod hc hd
  unfold Bounded
  omega

/-- A single polynomial bound for the numerator pair and denominator. -/
def limit (B : ℤ) : ℤ :=
  let C := 2*(B*B)
  let N := C*(C+1)+1
  2*(B*N)*(B+1)+1

def Same (B x y m X Y M : ℤ) : Prop :=
  ∀ a b c : ℤ, Bounded B a → Bounded B b → Bounded B c →
    Keeps (a*x+b*y+c*m) (a*X+b*Y+c*M)

/-- All bounded linear comparisons in two ratios are preserved at once.
Only the coefficient bound enters the size of the replacement. -/
theorem two {y m : ℤ} (hB : 1≤B) (hx : 0≤x) (hy : 0≤y) (hm : 0<m) :
    ∃ X Y M : ℤ, 0≤X ∧ X≤limit B ∧ 0≤Y ∧ Y≤limit B ∧ 0<M ∧ M≤limit B ∧
      Same B x y m X Y M := by
  let C := 2*(B*B)
  let N := C*(C+1)+1
  have hC : 1≤C := by unfold C; nlinarith only [hB]
  obtain ⟨Y,M,yp,yu,mp,mu,first⟩ := one hC hy hm
  have by' : Bounded N Y := by unfold Bounded N; omega
  have bm : Bounded N M := by unfold Bounded N; omega
  let R (a f g : ℤ) := Bounded B a ∧ ∃ b c, Bounded B b ∧ Bounded B c ∧
    f=b*y+c*m ∧ g=b*Y+c*M
  have start : R 1 0 0 := by
    refine ⟨?_,0,0,?_,?_,by simp,by simp⟩ <;> unfold Bounded <;> omega
  have bounds (a f g) (h : R a f g) : Bounded B a ∧ Bounded (2*(B*N)) g := by
    obtain ⟨ha,b,c,hb,hc,_,rfl⟩ := h
    obtain ⟨u,v⟩ := prod hb by'
    obtain ⟨w,z⟩ := prod hc bm
    exact ⟨ha,by unfold Bounded; omega⟩
  have order (a f g d h i) (p : R a f g) (q : R d h i) :
      Keeps (a*h-d*f) (a*i-d*g) := by
    obtain ⟨ha,b,c,hb,hc,rfl,rfl⟩ := p
    obtain ⟨hd,e,j,he,hj,rfl,rfl⟩ := q
    have z := first _ _ (det ha he hd hb) (det ha hj hd hc)
    convert z using 1 <;> ring
  obtain ⟨X,t,xp,xu,tp,tu,last⟩ := lift R hx start bounds order
  have expand (y : ℤ) (p : 0≤y) (q : y≤N) : y*t ≤ limit B := by
    have g := mul_le_mul q tu tp.le (p.trans q)
    change y*t ≤ 2*(B*N)*(B+1)+1
    have n := mul_nonneg (p.trans q) (show 0≤B*(B+1) by nlinarith only [hB])
    linarith only [g,n]
  refine ⟨X,Y*t,M*t,xp,xu,mul_nonneg yp tp.le,expand _ yp by'.2,
    mul_pos mp tp,expand _ mp.le bm.2,?_⟩
  intro a b c ha hb hc
  have z := last a (b*y+c*m) (b*Y+c*M) ⟨ha,b,c,hb,hc,rfl,rfl⟩
  convert z using 1 <;> ring

#print axioms two
end PalletLoading.Support.Rays
