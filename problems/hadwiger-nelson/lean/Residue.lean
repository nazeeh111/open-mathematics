import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic

/- A five-colouring for a quotient of several algebraic unit graphs.
   The finite check is reduced by the Lean kernel. -/

namespace PlaneSix.Residue
abbrev R := ZMod 11
def table : List String := ["43402434121","32010343012","20143420134","01034302343",
  "12420143432","34301034321","43010243202","32104301034",
  "20243212143","02434101431","14321013212"]

def paint (x y : R) : Fin 5 :=
  let c := (table.getD y.val "").toList.getD x.val '0'
  ⟨(c.toNat - 48) % 5, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem unit_offsets : ∀ a b : R, a^2+b^2=1 →
    ∀ x y : R, paint x y ≠ paint (x+a) (y+b) := by
  decide +kernel

theorem lift {α : Type*} (P Q : α → R) (G : α → α → Prop)
    (step : ∀ u v, G u v → (P v-P u)^2+(Q v-Q u)^2=1) :
    ∃ f : α → Fin 5, ∀ u v, G u v → f u ≠ f v := by
  refine ⟨fun x => paint (P x) (Q x), ?_⟩
  intro u v h
  simpa using unit_offsets _ _ (step u v h) (P u) (Q u)

structure Pt where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def unitStep (L D : ℤ) (u v : Pt) : Prop :=
  let a := v.a-u.a
  let b := v.b-u.b
  let c := v.c-u.c
  let d := v.d-u.d
  a^2+3*L*b^2+3*c^2+L*d^2=D^2 ∧ a*b+c*d=0

lemma collapse (a b c d L D : ℤ) (l : R) (hl : l^2=(L:R))
    (he : a^2+3*L*b^2+3*c^2+L*d^2=D^2) (hf : a*b+c*d=0) :
    ((a:R)+5*l*b)^2+(5*(c:R)+l*d)^2=(D:R)^2 := by
  have h3 : (5:R)^2=3 := by decide +kernel
  have h : (a:R)^2+3*L*b^2+3*c^2+L*d^2=(D:R)^2 := by
    have hh := congrArg (fun z : ℤ => (z : R)) he
    push_cast at hh
    exact hh
  have g : (a:R)*b+c*d=0 := by
    have hh := congrArg (fun z : ℤ => (z : R)) hf
    push_cast at hh
    exact hh
  calc
    _ = (a:R)^2+5^2*l^2*b^2+5^2*c^2+l^2*d^2+10*l*(a*b+c*d) := by ring
    _ = _ := by rw [h3, hl, g, mul_zero, add_zero, h]

theorem lattice (L D : ℤ) (l r : R) (hl : l^2=(L:R)) (hr : (D:R)*r=1) :
    ∃ f : Pt → Fin 5, ∀ u v, unitStep L D u v → f u ≠ f v := by
  apply lift (fun z => ((z.a:R)+5*l*z.b)*r) (fun z => (5*(z.c:R)+l*z.d)*r)
  intro u v h
  have e := collapse (v.a-u.a) (v.b-u.b) (v.c-u.c) (v.d-u.d) L D l hl h.1 h.2
  simp only [Int.cast_sub] at e
  calc
    _ = (((v.a:R)-u.a+5*l*(v.b-u.b))^2+
        (5*((v.c:R)-u.c)+l*(v.d-u.d))^2)*r^2 := by ring
    _ = 1 := by rw [e, ← mul_pow, hr, one_pow]

theorem eleven :
    ∃ f : Pt → Fin 5, ∀ u v, unitStep 11 12 u v → f u ≠ f v :=
  lattice 11 12 0 1 (by decide +kernel) (by decide +kernel)

theorem five :
    ∃ f : Pt → Fin 5, ∀ u v, unitStep 5 42 u v → f u ≠ f v :=
  lattice 5 42 4 5 (by decide +kernel) (by decide +kernel)


noncomputable section

/- In both applications 3L is nonsquare modulo 13. Descent avoids any
   independence assumptions on the radicals in the real embedding. -/
def anisotropic (M : ℤ) : Prop :=
  ∀ x y : ZMod 13, x^2=(M : ZMod 13)*y^2 → x=0 ∧ y=0

lemma descent (M : ℤ) (hM : anisotropic M) (m n : ℤ)
    (h : m^2=M*n^2) : m=0 ∧ n=0 := by
  by_cases h0 : n=0
  · subst n
    simp at h
    exact ⟨h,rfl⟩
  have hc := congrArg (fun z : ℤ => (z : ZMod 13)) h
  push_cast at hc
  obtain ⟨hx,hy⟩ := hM _ _ hc
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 13).mp hx
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp hy
  change m=13*a at ha
  change n=13*b at hb
  rw [ha,hb] at h
  have g : a^2=M*b^2 := by linarith only [h]
  obtain ⟨ha0,hb0⟩ := descent M hM a b g
  rw [ha0] at ha
  rw [hb0] at hb
  simp [ha,hb]
termination_by n.natAbs
decreasing_by omega

def pos (L D : ℤ) (u : Pt) : ℝ × ℝ :=
  (((u.a : ℝ)+(u.b : ℝ)*Real.sqrt 3*Real.sqrt (L : ℝ))/(D:ℝ),
   ((u.c : ℝ)*Real.sqrt 3+(u.d : ℝ)*Real.sqrt (L:ℝ))/(D:ℝ))

def unit (u v : ℝ × ℝ) : Prop :=
  (v.1-u.1)^2+(v.2-u.2)^2=1

lemma integer_step (L D : ℤ) (hl : 0≤L) (hd : D ≠ 0)
    (hm : anisotropic (3*L)) (u v : Pt) (h : unit (pos L D u) (pos L D v)) :
    unitStep L D u v := by
  have d0 : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  let a := v.a-u.a
  let b := v.b-u.b
  let c := v.c-u.c
  let d := v.d-u.d
  let m := a^2+3*L*b^2+3*c^2+L*d^2-D^2
  let n := 2*(a*b+c*d)
  have s := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have t := Real.sq_sqrt (show (0:ℝ)≤(L:ℝ) by exact_mod_cast hl)
  have step : ((a:ℝ)+b*Real.sqrt 3*Real.sqrt (L:ℝ))^2+
       ((c:ℝ)*Real.sqrt 3+d*Real.sqrt (L:ℝ))^2=(D:ℝ)^2 := by
    simp only [unit,pos] at h
    rw [← sub_div,← sub_div, div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 d0)] at h
    dsimp [a,b,c,d]
    push_cast
    linarith only [h]
  have split : (m:ℝ) = -((n:ℝ)*Real.sqrt 3*Real.sqrt (L:ℝ)) := by
    dsimp [m,n]
    push_cast
    linear_combination step - (b:ℝ)^2 * Real.sqrt (L:ℝ)^2 * s -
      (3*(b:ℝ)^2+(d:ℝ)^2)*t - (c:ℝ)^2*s
  have e : (m:ℝ)^2=3*(L:ℝ)*(n:ℝ)^2 := by
    rw [split, neg_sq, mul_pow, mul_pow, s,t]
    ring
  have ei : m^2=3*L*n^2 := by exact_mod_cast e
  obtain ⟨g,k⟩ := descent _ hm m n ei
  change a^2+3*L*b^2+3*c^2+L*d^2=D^2 ∧ a*b+c*d=0
  exact ⟨sub_eq_zero.mp g, (mul_eq_zero.mp k).resolve_left (by decide)⟩

def fiveOn (S : Set (ℝ × ℝ)) : Prop :=
  ∃ f : S → Fin 5, ∀ u v : S, unit u.val v.val → f u ≠ f v

theorem geometric (L D : ℤ) (hl : 0≤L) (hd : D ≠ 0)
    (hm : anisotropic (3*L)) (colour : ∃ f : Pt → Fin 5,
    ∀ u v, unitStep L D u v → f u ≠ f v) :
    fiveOn (Set.range (pos L D)) := by
  obtain ⟨f,hf⟩ := colour
  refine ⟨fun z => f (Classical.choose z.property), ?_⟩
  intro u v h
  apply hf
  apply integer_step L D hl hd hm
  rw [Classical.choose_spec u.property, Classical.choose_spec v.property]
  exact h

theorem realEleven : fiveOn (Set.range (pos 11 12)) :=
  geometric 11 12 (by decide) (by decide) (by unfold anisotropic; decide +kernel) eleven

theorem realFive : fiveOn (Set.range (pos 5 42)) :=
  geometric 5 42 (by decide) (by decide) (by unfold anisotropic; decide +kernel) five

end
end PlaneSix.Residue

/-! Clear a denominator containing powers of 11. The extra factor is a
    formal square root of 11. Only one congruence per edge is required. -/
namespace PlaneSix.Residue

lemma zero_pair (u v z : ℤ) (e : u^2+v^2=11*z) :
    ∃ a b : ℤ, u=11*a ∧ v=11*b := by
  have h := congrArg (fun x : ℤ => (x:R)) e
  push_cast at h
  rw [show (11:R)=0 by decide +kernel,zero_mul] at h
  have sep : ∀ a b : R, a^2+b^2=0 → a=0 ∧ b=0 := by decide +kernel
  obtain ⟨hx,hy⟩ := sep _ _ h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 11).mp hx
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 11).mp hy
  exact ⟨a,b,ha,hb⟩

lemma peel (k : ℕ) (u v p q z : ℤ)
    (e : u^2+v^2+11*(p^2+q^2)=(11^k:ℤ)^2*z) :
    ∃ a b c d : ℤ, u=11^k*a ∧ v=11^k*b ∧ a^2+b^2+11*(c^2+d^2)=z := by
  induction k generalizing u v p q with
  | zero => exact ⟨u,v,p,q,by simp,by simp,by simpa using e⟩
  | succ k ih =>
    rw [pow_succ (11:ℤ) k] at e
    obtain ⟨a,b,hu,hv⟩ := zero_pair u v (11*(11^k)^2*z-(p^2+q^2))
      (by linarith only [e])
    rw [hu,hv] at e
    obtain ⟨c,d,hp,hq⟩ := zero_pair p q ((11^k)^2*z-(a^2+b^2))
      (by linarith only [e])
    rw [hp,hq] at e
    obtain ⟨x,y,s,t,hx,hy,h⟩ := ih a b c d (by linarith only [e])
    exact ⟨x,y,s,t,by rw [hu,hx,pow_succ]; ring,by rw [hv,hy,pow_succ]; ring,h⟩

lemma digit (m n a : ℤ) (k : ℕ) (h : n-m=11^k*a) :
    n/11^k - m/11^k = a := by
  have t : (11:ℤ)^k ≠ 0 := pow_ne_zero _ (by decide)
  rw [show n=m+11^k*a by linarith, Int.add_mul_ediv_left _ _ t]
  ring

/-- A finite precision sufficient condition for a five-colouring, even
when the common denominator is divisible by 11. -/
theorem from_congruences {α : Type*} (G : α → α → Prop)
    (x y : α → ℤ) (k : ℕ) (D : ℤ) (r : R) (hr : (D:R)*r=1)
    (step : ∀ u v, G u v → ∃ p q t : ℤ,
      (x v-x u)^2+(y v-y u)^2 + 11*(p^2+q^2)=(11^k:ℤ)^2*(D^2+11*t)) :
    ∃ f : α → Fin 5, ∀ u v, G u v → f u ≠ f v := by
  apply lift (fun z => ((x z/11^k : ℤ):R)*r) (fun z => ((y z/11^k : ℤ):R)*r)
  intro u v h
  obtain ⟨p,q,t,e⟩ := step u v h
  obtain ⟨a,b,c,d,hx,hy,hz⟩ := peel k _ _ p q _ e
  have he := congrArg (fun z : ℤ => (z:R)) hz
  push_cast at he
  rw [show (11:R)=0 by decide +kernel,zero_mul,zero_mul,add_zero,add_zero] at he
  rw [← sub_mul, ← sub_mul, ← Int.cast_sub, ← Int.cast_sub,
    digit _ _ _ k hx, digit _ _ _ k hy, mul_pow,mul_pow,
    ← add_mul, he, ← mul_pow, hr, one_pow]
end PlaneSix.Residue
