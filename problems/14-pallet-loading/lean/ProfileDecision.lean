import ProfileMembership
import ProfileNarrow
import ProfileDivisible

/-! A single statement for the three remainders. It covers every
triangular width with at most three horizontal slots. -/

namespace PalletLoading.Support.Sampling.Profile
open AxisChange Progression

variable {W H a b g p r P R m k l : ℕ}

def Supported (P R : ℕ) := R%P=0 ∨ R%P=1 ∨ R%P+1=P

def PlusTest (H a b P R m k l : ℕ) :=
  let s := primary R m l
  let δ := b-m*a
  let r := secondary H a δ s
  LowerHull H a b P m k l s ∨
    (level H a δ s<H/a ∧ s-r<P-1 ∧ LowerHull H a b P m k l r)

def MinusTest (H a b P R m k l : ℕ) :=
  let s := firstCap H b R m l
  let δ := m*a-b
  let r := nextCap H a δ s
  UpperHull H a b P m k l s ∨
    (r≤H/b ∧ r-s<P ∧ UpperHull H a b P m k l r)

/-- The branch for a zero remainder needs just one hull test. -/
def Test (H a b P R k l : ℕ) :=
  if R%P=0 then LowerHull H a b P (R/P) k l 0
  else if R%P=1 then PlusTest H a b P R (R/P) k l
  else MinusTest H a b P R (R/P+1) k l

theorem Triangle.plus_test (d : Triangle W a b P R m) (p : 2≤P)
    (base : R=m*P+1) :
    RealSplit W H a b k l ↔ PlusTest H a b P R m k l := by
  rw [d.two_candidates p base]
  dsimp only [PlusTest]
  simp only [supply_hull d.ha d.hb d.hp d.hm]

theorem OneLess.minus_test (d : OneLess W a b P R m) (p : 2≤P)
    (mult : 2≤m) :
    RealSplit W H a b k l ↔ MinusTest H a b P R m k l := by
  rw [d.two_candidates p mult]
  dsimp only [MinusTest]
  simp only [capped_hull d.ha d.hb d.hp d.hm]

theorem decision (ha : 0<a) (hb : 0<b) (hp : 0<P) (le : P≤R)
    (x : P*b≤W) (y : R*a≤W) (fits : FitsInto W b a (P*R) R P)
    (rem : Supported P R) :
    (RealSplit W H a b k l ↔ Test H a b P R k l) ∧
    (RealSplit W H a b k l ↔ ∃ c≤8, GridPlan a b W H c k l) := by
  let m := R/P
  have hm : 0<m := (Nat.le_div_iff_mul_le hp).mpr (by simpa using le)
  have mod := Nat.mod_lt R hp
  have decomp : m*P+R%P=R := by rw [mul_comm]; exact Nat.div_add_mod _ _
  unfold Test
  by_cases zero : R%P=0
  · rw [if_pos zero]
    have eq : R=m*P := by omega
    have d : Triangle W a b P R m := ⟨ha,hb,hp,hm,x,y,fits,Or.inl eq⟩
    exact ⟨(d.proportional eq).trans (supply_hull ha hb hp hm),d.eight⟩
  rw [if_neg zero]
  have large : 2≤P := by omega
  by_cases one : R%P=1
  · rw [if_pos one]
    have eq : R=m*P+1 := by omega
    have d : Triangle W a b P R m := ⟨ha,hb,hp,hm,x,y,fits,Or.inr eq⟩
    exact ⟨d.plus_test large eq,d.eight⟩
  rw [if_neg one]
  unfold Supported at rem
  have eq : R+1=(m+1)*P := by rw [add_mul,one_mul]; omega
  have d : OneLess W a b P R (m+1) :=
    ⟨ha,hb,hp,hp.trans_le le,Nat.succ_pos _,x,y,fits,eq⟩
  refine ⟨d.minus_test large (by omega),?_,fun ⟨_,_,z⟩ => z.sound⟩
  intro s
  obtain ⟨c,h,f⟩ := d.seven.mp s
  exact ⟨c,by omega,f⟩

/-- P and R are computed directly from the width. No coprimality
assumptions are needed for the all-split criterion. -/
theorem wall_test (ha : 0<a) (ab : a≤b) (wide : b≤W)
    (f : FitsInto W b a (W/b*(W/a)) (W/a) (W/b))
    (rem : Supported (W/b) (W/a)) :
    (RealSplit W H a b k l ↔ Test H a b (W/b) (W/a) k l) ∧
    (RealSplit W H a b k l ↔ ∃ c≤8, GridPlan a b W H c k l) := by
  have hb := ha.trans_le ab
  have hp : 0<W/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using wide)
  have le := (Nat.le_div_iff_mul_le ha).mpr
    ((Nat.mul_le_mul_left (W/b) ab).trans (Nat.div_mul_le_self W b))
  exact decision ha hb hp le (Nat.div_mul_le_self W b) (Nat.div_mul_le_self W a) f rem

theorem small_width (ha : 0<a) (ab : a≤b) (wide : b≤W) (small : W/b≤3)
    (f : FitsInto W b a (W/b*(W/a)) (W/a) (W/b)) :
    (RealSplit W H a b k l ↔ Test H a b (W/b) (W/a) k l) ∧
    (RealSplit W H a b k l ↔ ∃ c≤8, GridPlan a b W H c k l) := by
  apply wall_test ha ab wide f
  have hp : 0<W/b := (Nat.le_div_iff_mul_le (ha.trans_le ab)).mpr (by simpa using wide)
  have := Nat.mod_lt (W/a) hp
  unfold Supported
  omega

#print axioms Triangle.plus_test
#print axioms OneLess.minus_test
#print axioms decision
#print axioms wall_test
#print axioms small_width
end PalletLoading.Support.Sampling.Profile
