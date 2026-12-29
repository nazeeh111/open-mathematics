import SampleFinite

/-!
Three possible choices of axes and five integer variables.

The orientation count k is the same in the two systems because the
board is transposed for the second unit. Hence each choice of axis
switches at most once as k increases. The only free integer variables
are k and the two selected heights for each unit.
-/

namespace PalletLoading.Support.Sampling

variable {W H u v a b k l n j r J R i h : ℕ} {z w : ℝ}

/-- For one unit, choose the width if its slope allows it.
If the width is too steep the height must pass its own slope check. -/
def Side (W H u v j r k l c e : ℕ) (width : Bool) : Prop :=
  if width then k≤H/u*j ∧ FiniteFirst W H u v k l c e
  else H/u*j<k ∧ l≤W/u*r ∧ FiniteFirst H W u v l k c e

private theorem single (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H)
    (X : Crossing W u v i j z) (Y : Crossing H u v h r w)
    (ck : k≤W/v*(H/u)) (cl : l≤W/u*(H/v)) :
    RealTable W H u v k l ↔ ∃ c e, Side W H u v j r k l c e (decide (k≤H/u*j)) := by
  by_cases a : k≤H/u*j
  · simp only [Side,decide_eq_true a,if_true,a,true_and]
    exact finite_entries hu hv fw fh cl X a
  · have gt := not_le.mp a
    simp only [Side,decide_eq_false a,Bool.false_eq_true,if_false,gt,true_and]
    rw [mul_comm (W/v)] at ck
    constructor
    · intro t
      obtain ⟨_,_,f⟩ := t.first
      have slope := (f.choice X Y).resolve_left a
      obtain ⟨c,e,b⟩ := (finite_entries hu hv fh fw ck Y slope).mp t.turn
      exact ⟨c,e,slope,b⟩
    · rintro ⟨c,e,slope,f⟩
      exact ((finite_entries hu hv fh fw ck Y slope).mpr ⟨c,e,f⟩).turn

private theorem flag {c e : ℕ} {width : Bool} (s : Side W H u v j r k l c e width) :
    width = decide (k≤H/u*j) := by
  cases width
  · have hi : H/u*j<k := s.1
    exact (decide_eq_false (not_le.mpr hi)).symm
  · have lo : k≤H/u*j := s.1
    exact (decide_eq_true lo).symm

/-- Two initial intervals, a possible middle interval, and a final
interval have at most three different pairs of decisions. -/
def choices (s t : ℕ) (b : Fin 3) : Bool × Bool :=
  if b.val=0 then (true,true)
  else if b.val=1 then (decide (t<s),decide (s≤t))
  else (false,false)

private theorem choose (s t k : ℕ) :
    ∃ b : Fin 3, choices s t b=(decide (k≤s),decide (k≤t)) := by
  by_cases a : k≤s <;> by_cases d : k≤t
  · exact ⟨0,by simp [choices,a,d]⟩
  · exact ⟨1,by simp [choices,a,d,show t<s by omega,show ¬s≤t by omega]⟩
  · exact ⟨1,by simp [choices,a,d,show ¬t<s by omega,show s≤t by omega]⟩
  · exact ⟨2,by simp [choices,a,d]⟩

/-- The inequalities for a fixed choice of axes. The five unknowns
are k, c, e, d and f, in that order. The four slopes depend only on
the input dimensions. -/
def System (W H a b n j r J R : ℕ) (mode : Fin 3) (k c e d f : ℕ) : Prop :=
  let pick := choices (H/a*j) (W/b*J) mode
  k≤n ∧ k≤W/b*(H/a) ∧ n-k≤W/a*(H/b) ∧
    Side W H a b j r k (n-k) c e pick.1 ∧ Side H W b a J R k (n-k) d f pick.2

def Passes (W H a b n k : ℕ) : Prop :=
  k≤n ∧ k≤W/b*(H/a) ∧ n-k≤W/a*(H/b) ∧
    RealTable W H a b k (n-k) ∧ RealTable W H b a (n-k) k

/-- A finite, dimension-dependent family of at most three systems
characterizes every split at every target total. The bounded lists of
ratios here are allowed to include redundant tests. -/
theorem three_systems (ha : 0<a) (hb : 0<b) (aw : a≤W) (ah : a≤H)
    (bw : b≤W) (bh : b≤H) :
    ∃ j r J R : ℕ, j≤W/b ∧ r≤H/b ∧ J≤H/a ∧ R≤W/a ∧
      ∀ n k : ℕ, Passes W H a b n k ↔
        ∃ mode : Fin 3, ∃ c e d f, System W H a b n j r J R mode k c e d f := by
  obtain ⟨i,j,z,X⟩ := exists_crossing ha hb bw
  obtain ⟨h,r,w,Y⟩ := exists_crossing ha hb bh
  obtain ⟨I,J,Z,U⟩ := exists_crossing hb ha ah
  obtain ⟨G,R,V,T⟩ := exists_crossing hb ha aw
  refine ⟨j,r,J,R,?_,?_,?_,?_,?_⟩
  · exact (Nat.le_div_iff_mul_le hb).mpr (by have := X.fits; omega)
  · exact (Nat.le_div_iff_mul_le hb).mpr (by have := Y.fits; omega)
  · exact (Nat.le_div_iff_mul_le ha).mpr (by have := U.fits; omega)
  · exact (Nat.le_div_iff_mul_le ha).mpr (by have := T.fits; omega)
  intro n k
  have second (ck : k≤W/b*(H/a)) (cl : n-k≤W/a*(H/b)) :=
    single hb ha ah aw U T (ck.trans_eq (mul_comm _ _)) (cl.trans_eq (mul_comm _ _))
  constructor
  · rintro ⟨tot,ck,cl,A,B⟩
    obtain ⟨c,e,c₁⟩ := (single ha hb bw bh X Y ck cl).mp A
    obtain ⟨d,f,c₂⟩ := (second ck cl).mp B.turn
    obtain ⟨mode,m⟩ := choose (H/a*j) (W/b*J) k
    refine ⟨mode,c,e,d,f,?_⟩
    unfold System
    rw [m]
    exact ⟨tot,ck,cl,c₁,c₂⟩
  · rintro ⟨mode,c,e,d,f,tot,ck,cl,A,B⟩
    have F := flag A
    have G := flag B
    rw [F] at A
    rw [G] at B
    exact ⟨tot,ck,cl,(single ha hb bw bh X Y ck cl).mpr ⟨c,e,A⟩,
      ((second ck cl).mpr ⟨d,f,B⟩).turn⟩

#print axioms three_systems
end PalletLoading.Support.Sampling
