import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Two arithmetic facts for box projections and the signed position
recursion under a map preserving equal differences. -/
namespace GolayChains
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- With the largest relative coordinate first and a second nonzero
coordinate next, the two opposite readings cannot both satisfy the
mixed radix divisibility condition. Here b is the digit length. -/
theorem axis_bound (N b a d t x y : ℤ)
    (hb : 10 ≤ b) (ha : 0 < a) (hd : 0 < d) (hda : 2*d ≤ a)
    (hN : d*N ≤ a^2) (ht : a ≤ t)
    (hx : 0 < x)
    (ep : b*(t+d)*x = 3*N) (em : b*(t-d)*y = 3*N) : False := by
  have sub : (t-d)*y=(t+d)*x := by
    apply mul_left_cancel₀ (show b≠0 by omega)
    rw [← mul_assoc,← mul_assoc b (t+d),ep,em]
  have inc : x<y := by
    by_contra hn
    have h := mul_le_mul_of_nonneg_left (show y≤x by omega)
      (show 0≤t-d by omega)
    have p := mul_pos hd hx
    nlinarith only [h,p,sub]
  have p : 0<(t-d)*(t+d) := mul_pos (by omega) (by omega)
  have q : 10*((t-d)*(t+d)) ≤ b*((t-d)*(t+d)) :=
    mul_le_mul_of_nonneg_right hb p.le
  have z : b*((t-d)*(t+d)) ≤ b*((t-d)*(t+d))*(y-x) := by
    have u := mul_le_mul_of_nonneg_left (show 1≤y-x by omega)
      (show 0 ≤ b*((t-d)*(t+d)) from mul_nonneg (by omega) p.le)
    simpa only [mul_one] using u
  have val : b*((t-d)*(t+d))*(y-x)=6*(d*N) := by
    calc
      _ = (t+d)*(b*(t-d)*y) - (t-d)*(b*(t+d)*x) := by ring
      _ = _ := by rw [ep,em]; ring
  have ad := mul_nonneg (show 0≤a-2*d by omega) (show 0≤a+2*d by omega)
  have at' := mul_nonneg (show 0≤t-a by omega) (show 0≤t+a by omega)
  have aa := mul_pos ha ha
  nlinarith only [q,z,val,ad,at',aa,hN]

/-- The exceptional weight-five offsets, in units of one third of the
within-row step. Reflecting the least significant coordinate cannot
leave a nonzero displacement in another coordinate. -/
theorem five_offsets (a n q u y z : ℤ) (ha : 0<a) (hq : 0<q)
    (hu : 0<u) (hn : 3*n=10*q*a) (hs : y+z=6*n*u)
    (hy : y=a ∨ y=2*a ∨ y=9*a ∨ y=12*a)
    (hz : z=a ∨ z=2*a ∨ z=9*a ∨ z=12*a) : False := by
  have e : y+z=20*a*(q*u) := by
    rw [hs,show 6*n*u=2*(3*n)*u by ring,hn]
    ring
  have pos := mul_pos hq hu
  by_cases t : q*u=1
  · rw [t] at e
    omega
  have k := mul_le_mul_of_nonneg_left (show 2≤q*u by omega) ha.le
  rw [show 20*a*(q*u)=20*(a*(q*u)) by ring] at e
  omega

section Positions
variable {A B U V : Type*} [AddCommGroup A] [AddCommGroup B]

def orient {G : Type*} [AddCommGroup G] (b : Bool) (x : G) : G :=
  if b then -x else x

def differences {I : Type*} (p : I → A) (p' : I → B) : Prop :=
  ∀ i j k l, p i-p j=p k-p l → p' i-p' j=p' k-p' l

def append (p : U → A) (x : V → A) (e : V → Bool) (i : U × V) : A :=
  x i.2 + orient (e i.2) (p i.1)

private lemma aux {G : Type*} [AddCommGroup G] (b : Bool) (i j : G) :
      orient b i-orient b j=orient b (i-j) := by
    cases b <;> simp [orient]
    abel
private lemma invol {G : Type*} [AddCommGroup G] (b : Bool) (i : G) :
      orient b (orient b i)=i := by cases b <;> simp [orient]
private lemma opp {G : Type*} [AddCommGroup G] (b c : Bool) (r : G) (h : b≠c) :
      orient b (orient c r) = -r := by
    cases b <;> cases c <;> simp [orient] at h ⊢

/-- Splitting off the last choice, including a possible reversal of the
prefix. The induced prefix still respects all equal differences.
The last positions retain all equality relations on within-row displacements. -/
theorem split_last (p : U → A) (x : V → A) (e : V → Bool)
    (u : U) (v : V) (f : U × V → B)
    (h : differences (append p x e) f) :
    ∃ (q : U → B) (y : V → B),
      f = append q y e ∧ differences p q ∧
      (∀ i j k l, e i=e j → e k=e l → x i-x j=x k-x l → y i-y j=y k-y l) := by
  let q (i : U) := orient (e v) (f (i,v)-f (u,v))
  let y (j : V) := f (u,j)
  refine ⟨q,y,?_,?_,?_⟩
  · funext w
    obtain ⟨i,j⟩:=w
    by_cases s : e j=e v
    · have eq := h (i,j) (u,j) (i,v) (u,v) (by simp only [append,s,add_sub_add_left_eq_sub])
      simp only [append,q,y,s,invol]
      rw [←eq]
      abel
    · have eq := h (i,j) (u,j) (u,v) (i,v) (by
        simp only [append,add_sub_add_left_eq_sub,aux]
        have r := congrArg (fun u : A => orient (e j) u) (opp (e j) (e v) (p u-p i) s)
        change orient (e j) (orient (e j) (orient (e v) (p u-p i))) = orient (e j) (-(p u-p i)) at r
        rw [invol] at r
        rw [r,neg_sub])
      simp only [append,q,y,opp _ _ _ s]
      rw [neg_sub,←eq]
      abel
  · intro i j k l t
    have r := h (i,v) (j,v) (k,v) (l,v) (by
      simp only [append,add_sub_add_left_eq_sub,aux,t])
    simp only [q,aux,sub_sub_sub_cancel_right,r]
  · intro i j k l hij hkl t
    exact h (u,i) (u,j) (u,k) (u,l) (by simpa only
      [append,hij,hkl,add_sub_add_right_eq_sub] using t)

end Positions
#print axioms axis_bound
#print axioms five_offsets
#print axioms split_last
end GolayChains
