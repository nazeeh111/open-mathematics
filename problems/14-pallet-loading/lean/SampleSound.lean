import SampleReject

/-! Rejection for the original real-coordinate problem.
The verifier may keep the upper boxes on the four heights throughout.
These boxes follow from the zero-ratio rows, even if those rows are
omitted from a sparse certificate. The four chosen slopes also have
checks involving only integer calculations. -/

namespace PalletLoading.Support.Sampling
open AxisChange

variable {W H a b u v n k l j r J R c e : ℕ}

theorem passes_of_real (ha : 0<a) (hb : 0<b) (pack : RealPacks W H a b n) :
    ∃ k, Passes W H a b n k := by
  obtain ⟨k,l,t,x,y,g,h⟩ := real_tables ha hb pack
  refine ⟨k,?_⟩
  unfold Passes
  rw [show n-k=l by omega]
  exact ⟨by omega,x,y,g,h⟩

/-- Direct composition of the packing theorem and the three systems. -/
theorem systems_of_real (ha : 0<a) (hb : 0<b) (aw : a≤W) (ah : a≤H)
    (bw : b≤W) (bh : b≤H) :
    ∃ j r J R : ℕ, j≤W/b ∧ r≤H/b ∧ J≤H/a ∧ R≤W/a ∧
      ∀ n, RealPacks W H a b n →
        ∃ mode : Fin 3, ∃ k c e d f, System W H a b n j r J R mode k c e d f := by
  obtain ⟨j,r,J,R,x,y,z,w,g⟩ := three_systems ha hb aw ah bw bh
  refine ⟨j,r,J,R,x,y,z,w,?_⟩
  intro n pack
  obtain ⟨k,p⟩ := passes_of_real ha hb pack
  obtain ⟨mode,c,e,d,f,s⟩ := (g n k).mp p
  exact ⟨mode,k,c,e,d,f,s⟩

namespace Certificates
open Helly

/-- An active fitting pair at the first crossing with intercept at
most half the initial height suffices. The steepest such pair works. -/
def SlopeOK (W u v j : ℕ) : Prop :=
  ∃ i≤W/u, 0<j ∧ 2*i≤W/u ∧ i*u+j*v≤W ∧
    wall W u v j (W/u+1-i) ≤ (W/u+1)*j

theorem slope_iff (hu : 0<u) (hv : 0<v) :
    SlopeOK W u v j ↔ ∃ i z, Crossing W u v i j z := by
  let P := W/u
  constructor
  · rintro ⟨i,le,jp,half,fit,upper⟩
    let z := ((P+1-i:ℕ):ℝ)/j
    have jr : (0:ℝ)<j := by exact_mod_cast jp
    have non : 0<P+1-i := Nat.sub_pos_of_lt (Nat.lt_succ_of_le le)
    refine ⟨i,z,div_pos (by exact_mod_cast non) jr,jp,fit,?_,?_,half⟩
    · intro x y good
      have m := (wall_le_iff hu hv).mp upper x y good
      have h : (x:ℝ)*j+y*((P+1-i:ℕ):ℝ) ≤ ((P:ℝ)+1)*j := by exact_mod_cast m
      apply le_of_mul_le_mul_right _ jr
      unfold z
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ jr.ne']
      exact h
    · unfold z
      rw [mul_div_cancel₀ _ jr.ne']
      rw [Nat.cast_sub (Nat.le_succ_of_le le),Nat.cast_succ]
      ring
  · rintro ⟨i,z,h⟩
    have le : i≤W/u := by have := h.half; omega
    refine ⟨i,le,h.slope,h.half,h.fits,(wall_le_iff hu hv).mpr ?_⟩
    intro x y good
    have w := mul_le_mul_of_nonneg_right (h.upper x y good) (Nat.cast_nonneg j : (0:ℝ)≤j)
    have a := congrArg (fun z : ℝ => (y:ℝ)*z) h.active
    have g : (x:ℝ)*j+y*((W/u+1-i:ℕ):ℝ) ≤ (((W/u:ℕ):ℝ)+1)*j := by
      rw [Nat.cast_sub (Nat.le_succ_of_le le),Nat.cast_succ]
      linarith only [w,a]
    exact_mod_cast g

structure Valid (W H a b j r J R : ℕ) : Prop where
  ha : 0<a
  hb : 0<b
  aw : a≤W
  ah : a≤H
  bw : b≤W
  bh : b≤H
  firstX : SlopeOK W a b j
  firstY : SlopeOK H a b r
  secondX : SlopeOK H b a J
  secondY : SlopeOK W b a R

theorem valid_exists (ha : 0<a) (hb : 0<b) (aw : a≤W) (ah : a≤H)
    (bw : b≤W) (bh : b≤H) : ∃ j r J R, Valid W H a b j r J R := by
  obtain ⟨i,j,x,A⟩ := exists_crossing ha hb bw
  obtain ⟨h,r,y,B⟩ := exists_crossing ha hb bh
  obtain ⟨I,J,X,C⟩ := exists_crossing hb ha ah
  obtain ⟨u,R,Y,D⟩ := exists_crossing hb ha aw
  exact ⟨j,r,J,R,ha,hb,aw,ah,bw,bh,(slope_iff ha hb).mpr ⟨i,x,A⟩,
    (slope_iff ha hb).mpr ⟨h,y,B⟩,(slope_iff hb ha).mpr ⟨I,X,C⟩,
    (slope_iff hb ha).mpr ⟨u,Y,D⟩⟩

def limits (W H u c e : ℕ) (width : Bool) : Prop :=
  if width then c≤W/u*(H/u) ∧ e≤(W/u+1)*(H/u)
  else c≤H/u*(W/u) ∧ e≤(H/u+1)*(W/u)

private theorem bounded_side (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H)
    (X : SlopeOK W u v j) (Y : SlopeOK H u v r)
    (ck : k≤W/v*(H/u)) (cl : l≤W/u*(H/v)) (t : RealTable W H u v k l) :
    ∃ c e, Side W H u v j r k l c e (decide (k≤H/u*j)) ∧
      limits W H u c e (decide (k≤H/u*j)) := by
  obtain ⟨_,_,x⟩ := (slope_iff hu hv).mp X
  obtain ⟨_,_,y⟩ := (slope_iff hu hv).mp Y
  obtain ⟨c,e,f⟩ := t.first
  by_cases h : k≤H/u*j
  · rw [decide_eq_true h]
    exact ⟨c,_,⟨h,(finite_first hu hv fw fh cl).mpr ⟨le_max_right _ _,f.raise⟩⟩,
      f.left.zero hu,f.raise.right.zero hu⟩
  · rw [decide_eq_false h]
    rw [mul_comm (W/v)] at ck
    obtain ⟨d,b,g⟩ := t.turn.first
    exact ⟨d,_,⟨not_le.mp h,(f.choice x y).resolve_left h,
      (finite_first hu hv fh fw ck).mpr ⟨le_max_right _ _,g.raise⟩⟩,
      g.left.zero hu,g.raise.right.zero hu⟩

private theorem sufficient {side : Bool} (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H)
    (X : SlopeOK W u v j) (Y : SlopeOK H u v r)
    (ck : k≤W/v*(H/u)) (cl : l≤W/u*(H/v)) (s : Side W H u v j r k l c e side) :
    RealTable W H u v k l := by
  obtain ⟨_,_,x⟩ := (slope_iff hu hv).mp X
  obtain ⟨_,_,y⟩ := (slope_iff hu hv).mp Y
  cases side
  · rw [mul_comm (W/v)] at ck
    exact ((finite_entries hu hv fh fw ck y s.2.1).mpr ⟨c,e,s.2.2⟩).turn
  · exact (finite_entries hu hv fw fh cl x s.1).mpr ⟨c,e,s.2⟩

private theorem modes (s t k : ℕ) :
    ∃ b : Fin 3, choices s t b=(decide (k≤s),decide (k≤t)) := by
  by_cases a : k≤s <;> by_cases d : k≤t
  · exact ⟨0,by simp [choices,a,d]⟩
  · exact ⟨1,by simp [choices,a,d,show t<s by omega,show ¬s≤t by omega]⟩
  · exact ⟨1,by simp [choices,a,d,show ¬t<s by omega,show s≤t by omega]⟩
  · exact ⟨2,by simp [choices,a,d]⟩

def Branch.bounded (B : Branch) (x : Point) : Prop :=
  B.domain x ∧ limits B.W B.H B.a (x 1) (x 2) B.flags.1 ∧
    limits B.H B.W B.b (x 3) (x 4) B.flags.2

def Branch.Rejects (B : Branch) (T : Finset Item) : Prop :=
  T⊆B.items ∧ T.card≤32 ∧ ∀ x, B.bounded x → ∃ i ∈ T, 0<B.eval i x

def Sparse (W H a b n j r J R : ℕ) (T : Fin 3 → Finset Item) : Prop :=
  (∑ mode, (T mode).card)≤96 ∧
    ∀ i, Branch.Rejects ⟨W,H,a,b,n,j,r,J,R,i⟩ (T i)

/-- Each passing split has a feasible integer vector respecting the two
zero-ratio boxes, even if an obstruction omitted those rows. -/
theorem Valid.witness (v : Valid W H a b j r J R) (h : Passes W H a b n k) :
    ∃ mode : Fin 3, ∃ x : Point, let B : Branch := ⟨W,H,a,b,n,j,r,J,R,mode⟩
      x 0=k ∧ B.bounded x ∧ ∀ i ∈ B.items, B.eval i x≤0 := by
  obtain ⟨t,ck,cl,f,g⟩ := h
  obtain ⟨c,e,s₁,b₁⟩ := bounded_side v.ha v.hb v.bw v.bh v.firstX v.firstY ck cl f
  obtain ⟨d,q,s₂,b₂⟩ := bounded_side v.hb v.ha v.ah v.aw v.secondX v.secondY
    (ck.trans_eq (mul_comm _ _)) (cl.trans_eq (mul_comm _ _)) g.turn
  obtain ⟨mode,m⟩ := modes (H/a*j) (W/b*J) k
  let x : Point := fun i =>
    if i=0 then k else if i=1 then c else if i=2 then e else if i=3 then d else q
  let B : Branch := ⟨W,H,a,b,n,j,r,J,R,mode⟩
  have flags : B.flags=(decide (k≤H/a*j),decide (k≤W/b*J)) := m
  have full : B.full k c e d q := by
    change System W H a b n j r J R mode k c e d q
    unfold System
    rw [m]
    exact ⟨t,ck,cl,s₁,s₂⟩
  obtain ⟨dom,ok⟩ := (B.full_iff x).mp full
  refine ⟨mode,x,rfl,⟨dom,?_,?_⟩,ok⟩
  · change limits W H a c e B.flags.1
    rw [flags]
    exact b₁
  · change limits H W b d q B.flags.2
    rw [flags]
    exact b₂

/-- For any four validated slopes, rejection with the implicit boxes
is exact for the sampling test. -/
theorem Valid.sparse_iff (v : Valid W H a b j r J R) :
    (¬∃ k, Passes W H a b n k) ↔ ∃ T, Sparse W H a b n j r J R T := by
  constructor
  · intro bad
    let B (i) : Branch := ⟨W,H,a,b,n,j,r,J,R,i⟩
    have pick (i : Fin 3) : ∃ T, (B i).Obstruction T := by
      apply (B i).core.mp
      rintro ⟨k,c,e,d,f,h⟩
      obtain ⟨t,ck,cl,s₁,s₂⟩ := h
      have x := sufficient v.ha v.hb v.bw v.bh v.firstX v.firstY ck cl s₁
      have y := sufficient v.hb v.ha v.ah v.aw v.secondX v.secondY
        (ck.trans_eq (mul_comm _ _)) (cl.trans_eq (mul_comm _ _)) s₂
      exact bad ⟨k,t,ck,cl,x,y.turn⟩
    choose T witness using pick
    refine ⟨T,?_,?_⟩
    · calc
        _ ≤ ∑ _i : Fin 3, (32:ℕ) := Finset.sum_le_sum fun i _ => (witness i).2.1
        _ = 96 := by simp
    · intro i
      obtain ⟨sub,size,fail⟩ := witness i
      exact ⟨sub,size,fun x ok => fail x ok.1⟩
  · rintro ⟨T,_,block⟩ ⟨k,h⟩
    obtain ⟨i,x,_,ok,all⟩ := v.witness h
    obtain ⟨sub,_,fail⟩ := block i
    obtain ⟨row,mem,gt⟩ := fail x ok
    exact (not_le.mpr gt) (all row (sub mem))

theorem sparse_sound {T : Fin 3 → Finset Item}
    (v : Valid W H a b j r J R) (s : Sparse W H a b n j r J R T) :
    ¬RealPacks W H a b n :=
  fun pack => v.sparse_iff.mpr ⟨T,s⟩ (passes_of_real v.ha v.hb pack)

#print axioms passes_of_real
#print axioms systems_of_real
#print axioms slope_iff
#print axioms valid_exists
#print axioms Valid.witness
#print axioms Valid.sparse_iff
#print axioms sparse_sound
end Certificates
end PalletLoading.Support.Sampling
