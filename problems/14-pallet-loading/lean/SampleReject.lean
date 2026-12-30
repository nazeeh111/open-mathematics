import SampleRows

/-! Each of the three systems needs at most 32 ratio rows to witness
infeasibility. The common domain keeps the orientation caps, total,
thresholds and adjacent height order. Every ratio code consists of
a unit label, a row type, a denominator and a numerator. -/

namespace PalletLoading.Support.Sampling.Certificates
open Finset Helly

abbrev Item := Bool × Slot

/-- The branch data are fixed before testing any point. -/
structure Branch where
  W : ℕ
  H : ℕ
  a : ℕ
  b : ℕ
  n : ℕ
  j : ℕ
  r : ℕ
  J : ℕ
  R : ℕ
  mode : Fin 3

namespace Branch
variable (B : Branch)

def flags := choices (B.H/B.a*B.j) (B.W/B.b*B.J) B.mode

def items := (univ : Finset Bool) ×ˢ slots (B.W+B.H+2)

def domain (x : Point) : Prop :=
  x 0≤B.n ∧ x 0≤B.W/B.b*(B.H/B.a) ∧ B.n-x 0≤B.W/B.a*(B.H/B.b) ∧
  guard B.W B.H B.a B.j B.r (x 0) (B.n-x 0) (x 1) (x 2) B.flags.1 ∧
  guard B.H B.W B.b B.J B.R (x 0) (B.n-x 0) (x 3) (x 4) B.flags.2

def eval (i : Item) (x : Point) : ℤ :=
  if i.1 then signed B.W B.H B.a B.b B.flags.1 i.2 (x 0) (B.n-x 0) (x 1) (x 2)
  else signed B.H B.W B.b B.a B.flags.2 i.2 (x 0) (B.n-x 0) (x 3) (x 4)

def full (k c e d f : ℕ) :=
  System B.W B.H B.a B.b B.n B.j B.r B.J B.R B.mode k c e d f

theorem full_iff (x : Point) :
    B.full (x 0) (x 1) (x 2) (x 3) (x 4) ↔
      B.domain x ∧ ∀ i ∈ B.items, B.eval i x≤0 := by
  have w : B.W+1<B.W+B.H+2 := by omega
  have h : B.H+1<B.W+B.H+2 := by omega
  dsimp only [full,System]
  rw [side_iff w h,side_iff h w]
  constructor
  · rintro ⟨t,a,b,⟨d,g⟩,⟨e,j⟩⟩
    refine ⟨⟨t,a,b,d,e⟩,?_⟩
    rintro ⟨flag,i⟩ mem
    cases flag
    · exact j i (mem_product.mp mem).2
    · exact g i (mem_product.mp mem).2
  · rintro ⟨⟨t,a,b,d,e⟩,f⟩
    exact ⟨t,a,b,⟨d,fun i m => f (true,i) (mem_product.mpr ⟨mem_univ _,m⟩)⟩,
      ⟨e,fun i m => f (false,i) (mem_product.mpr ⟨mem_univ _,m⟩)⟩⟩

private theorem complement {x y z : Point}
    (a : B.domain x) (b : B.domain y) (h : Midpoint x y z) :
    B.n-z 0+(B.n-z 0)=B.n-x 0+(B.n-y 0) := by
  have := h 0
  have i := a.1
  have j := b.1
  omega

theorem closed (x y z : Point)
    (a : B.domain x) (b : B.domain y) (h : Midpoint x y z) : B.domain z := by
  have k := h 0
  have l := B.complement a b h
  obtain ⟨tx,cx,dx,e₁,e₂⟩ := a
  obtain ⟨ty,cy,dy,f₁,f₂⟩ := b
  exact ⟨by omega,by omega,by omega,
    guard_closed k l (h 1) (h 2) e₁ f₁,guard_closed k l (h 3) (h 4) e₂ f₂⟩

theorem linear (x y z : Point)
    (a : B.domain x) (b : B.domain y) (h : Midpoint x y z) :
    ∀ i ∈ B.items, 2*B.eval i z=B.eval i x+B.eval i y := by
  have l := B.complement a b h
  rintro ⟨flag,i⟩ _
  cases flag
  · exact signed_affine B.H B.W B.b B.a B.flags.2 i (h 0) l (h 3) (h 4)
  · exact signed_affine B.W B.H B.a B.b B.flags.1 i (h 0) l (h 1) (h 2)

/-- The selected rows alone exclude every point in the fixed domain. -/
def Obstruction (T : Finset Item) : Prop :=
  T⊆B.items ∧ T.card≤32 ∧ ∀ x, B.domain x → ∃ i ∈ T, 0<B.eval i x

theorem core :
    (¬∃ k c e d f, B.full k c e d f) ↔ ∃ T, B.Obstruction T := by
  constructor
  · intro bad
    apply five B.items B.domain B.eval B.closed B.linear
    intro x ok
    by_contra empty
    push_neg at empty
    exact bad ⟨_,_,_,_,_,(B.full_iff x).mpr ⟨ok,empty⟩⟩
  · rintro ⟨T,sub,_,fail⟩ ⟨k,c,e,d,f,h⟩
    let x : Point := fun i =>
      if i=0 then k else if i=1 then c else if i=2 then e else if i=3 then d else f
    obtain ⟨p,q⟩ := (B.full_iff x).mp h
    obtain ⟨i,mem,gt⟩ := fail x p
    exact (not_le.mpr gt) (q i (sub mem))

end Branch

variable {W H a b : ℕ}

/-- The slopes are chosen once for the four walls. A rejection for a
given target is equivalent to three obstructions with at most 96 indexed
inequalities in total. No list of tile positions enters this criterion. -/
theorem certificate (ha : 0<a) (hb : 0<b) (aw : a≤W) (ah : a≤H)
    (bw : b≤W) (bh : b≤H) :
    ∃ j r J R : ℕ, j≤W/b ∧ r≤H/b ∧ J≤H/a ∧ R≤W/a ∧
      ∀ n : ℕ, (¬∃ k, Passes W H a b n k) ↔
        ∃ T : Fin 3 → Finset Item, (∑ i, (T i).card)≤96 ∧
          ∀ i, Branch.Obstruction ⟨W,H,a,b,n,j,r,J,R,i⟩ (T i) := by
  obtain ⟨j,r,J,R,w,h,u,v,iff⟩ := three_systems ha hb aw ah bw bh
  refine ⟨j,r,J,R,w,h,u,v,?_⟩
  intro n
  let B (i) : Branch := ⟨W,H,a,b,n,j,r,J,R,i⟩
  constructor
  · intro no
    have pick (i : Fin 3) : ∃ T, (B i).Obstruction T := by
      apply (B i).core.mp
      rintro ⟨k,c,e,d,f,g⟩
      exact no ⟨k,(iff n k).mpr ⟨i,c,e,d,f,g⟩⟩
    choose T witness using pick
    refine ⟨T,?_,witness⟩
    calc
      _ ≤ ∑ _i : Fin 3, (32:ℕ) := sum_le_sum fun i _ => (witness i).2.1
      _ = 96 := by simp
  · rintro ⟨T,_,h⟩ ⟨k,p⟩
    obtain ⟨i,c,e,d,f,g⟩ := (iff n k).mp p
    exact (B i).core.mpr ⟨T i,h i⟩ ⟨k,c,e,d,f,g⟩

#print axioms Branch.full_iff
#print axioms Branch.closed
#print axioms Branch.linear
#print axioms Branch.core
#print axioms certificate
end PalletLoading.Support.Sampling.Certificates
