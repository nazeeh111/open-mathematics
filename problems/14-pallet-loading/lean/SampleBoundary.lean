import SampleProgression

/-! A boundary family where the two extreme profiles and the optimal
split have closed formulas. Here t short tiles fit across the width, but
replacing one of them by a long tile already exceeds the wall. -/

namespace PalletLoading.Support.Sampling.Progression.Boundary
open AxisChange

variable {W a b s t m x y : ℕ}

/-- The two pure width intercepts are t and t−1. -/
theorem width (ha : 0<a) (ab : a<b) (ht : 2≤t)
    (lo : t*a≤W) (hi : W<t*a+(b-a)) (gap : t*(b-a)≤b) :
    Width W a b 1 (t-1) t := by
  have d : a+(b-a)=b := Nat.add_sub_of_le ab.le
  have up := Nat.mul_le_mul_right (b-a) ht
  rw [two_mul] at up
  have one : b-a≤a := by omega
  have bal : t*a+t*(b-a)=t*b := by rw [← mul_add,d]
  have short : W/a=t := by
    have x := (Nat.le_div_iff_mul_le ha).mpr lo
    have y : W/a<t+1 := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [add_mul,one_mul]; omega)
    omega
  have long : W/b=t-1 := by
    have x : (t-1)*b≤W := by rw [Nat.sub_mul,one_mul]; omega
    have y : W/b<t := (Nat.div_lt_iff_lt_mul (ha.trans ab)).mpr (by omega)
    have := (Nat.le_div_iff_mul_le (ha.trans ab)).mpr x
    omega
  refine ⟨ha,ha.trans ab,by decide,by omega,by omega,?_,by simpa using long,
    by simpa using short,?_⟩
  · exact (Nat.coprime_self_sub_left (show 1≤t by omega)).mpr (by simp)
  · intro i j h
    rw [one_mul]
    by_cases zero : i=0
    · subst i
      have le : j≤t := by
        rw [← short]
        exact (Nat.le_div_iff_mul_le ha).mpr (by omega)
      rw [zero_mul,zero_add,mul_comm j]
      exact Nat.mul_le_mul_left (t-1) le
    · have many : i+j<t := by
        by_contra bad
        have cost := Nat.mul_le_mul_right a (not_lt.mp bad)
        have excess := Nat.mul_le_mul_right (b-a) (show 1≤i by omega)
        rw [add_mul] at cost
        rw [one_mul] at excess
        have eq : i*a+i*(b-a)=i*b := by rw [← mul_add,d]
        omega
      have both := Nat.mul_le_mul_right t (show i+j≤t-1 by omega)
      rw [add_mul] at both
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left j (Nat.sub_le t 1)) _).trans both

private theorem weight (ht : 2≤t) (x y : ℕ) :
    x*t+y*(t-1)+y=(x+y)*t := by
  have e : y*(t-1)+y=y*t := by
    have h := congrArg (fun z => y*z) (Nat.sub_add_cancel (show 1≤t by omega))
    simpa only [mul_add,mul_one] using h
  rw [add_mul,add_assoc,e]

/-- If a height profile uses fewer than m+s tiles then its weight is
at most (m+s−1)t. Otherwise its weight is at most mt+s(t−1).
Equality in either case singles out just one profile. -/
private theorem alternatives (ab : a<b) (ht : 2≤t) (gap : t*(b-a)<b)
    (fit : x*b+y*a≤m*b+s*a) :
    (x*t+y*(t-1)<(m+s-1)*t ∨ x=m+s-1 ∧ y=0) ∨
    (x*t+y*(t-1)<m*t+s*(t-1) ∨ x=m ∧ y=s) := by
  have val := weight ht x y
  have base := weight ht m s
  rcases lt_or_ge (x+y) (m+s) with fewer|many
  · left
    have bound := Nat.mul_le_mul_right t (show x+y≤m+s-1 by omega)
    by_cases h : x+y=m+s-1
    · rw [h] at val
      omega
    · have strict := Nat.mul_lt_mul_of_pos_right (show x+y<m+s-1 by omega)
        (show 0<t by omega)
      omega
  · right
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le many
    have eq := congrArg (fun z => z*b) e
    dsimp only at eq
    rw [add_mul,add_mul,add_mul] at eq
    have credit : s*(b-a)+d*b≤y*(b-a) := by
      have g : a+(b-a)=b := Nat.add_sub_of_le ab.le
      have i : s*a+s*(b-a)=s*b := by rw [← mul_add,g]
      have j : y*a+y*(b-a)=y*b := by rw [← mul_add,g]
      omega
    rw [e,add_mul (m+s)] at val
    by_cases zero : d=0
    · rw [zero,zero_mul,add_zero] at credit
      rw [zero,zero_mul,add_zero] at val
      have := Nat.le_of_mul_le_mul_right credit (Nat.sub_pos_of_lt ab)
      omega
    · have less : s+d*t<y := by
        by_contra bad
        have cost := Nat.mul_le_mul_right (b-a) (not_lt.mp bad)
        have high := Nat.mul_lt_mul_of_pos_left gap (show 0<d by omega)
        rw [add_mul,mul_assoc] at cost
        omega
      omega

def optimum (m s t : ℕ) := (m+s)*t-min s t

def best (s t k : ℕ) : Prop := (s≤t ∧ k=(t-1)*s) ∨ (t≤s ∧ k=0)

/-- Coordinates of both extremes, including the two-point tie. -/
theorem face (ab : a<b) (ht : 2≤t) (hs : 2≤s) (m : ℕ)
    (gap : t*(b-a)<b) (gap' : s*(b-a)<b) :
    ∃ i j D, Face (m*b+s*a) a b (t-1) t (optimum m s t) i j D ∧
      ∀ k, Term 1 (t-1) t j D k ↔ best s t k := by
  have full : (m+s-1)*b+0*a ≤ m*b+s*a := by
    rw [zero_mul,add_zero,Nat.sub_mul,one_mul,add_mul]
    have d : a+(b-a)=b := Nat.add_sub_of_le ab.le
    have f : s*a+s*(b-a)=s*b := by rw [← mul_add,d]
    omega
  have short := weight ht m s
  have long : (m+s-1)*t+t=(m+s)*t := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤m+s by omega)]
  have bound : FitsInto (m*b+s*a) b a (optimum m s t) t (t-1) := by
    intro x y fit
    have choices := alternatives ab ht gap fit
    unfold optimum
    rcases choices with (left|⟨rfl,rfl⟩)|(right|⟨rfl,rfl⟩) <;> try simp only [zero_mul,add_zero]
    all_goals omega
  rcases lt_trichotomy s t with lt|eq|gt
  · refine ⟨m,s,0,⟨bound,by simp,by simp,?_,?_⟩,?_⟩
    · simp only [optimum,mul_zero,add_zero]
      omega
    · intro x y fit tight
      unfold optimum at tight
      simp only [mul_zero,add_zero]
      rcases alternatives ab ht gap fit with (l|⟨rfl,rfl⟩)|(r|⟨rfl,rfl⟩) <;>
        try simp only [zero_mul,add_zero] at *
      all_goals omega
    · intro k
      simp [Term,best,lt.le,not_le.mpr lt]
  · subst s
    refine ⟨m,0,1,⟨bound,?_,by simp,?_,?_⟩,?_⟩
    · simpa only [mul_one,show m+(t-1)=m+t-1 by omega] using full
    · simp only [optimum,mul_one,zero_mul,add_zero,min_self,show m+(t-1)=m+t-1 by omega]
      omega
    · intro x y fit tight
      unfold optimum at tight
      simp only [mul_one,zero_add,show m+(t-1)=m+t-1 by omega]
      rcases alternatives ab ht gap fit with (l|⟨rfl,rfl⟩)|(r|⟨rfl,rfl⟩) <;>
        try simp only [zero_mul,add_zero] at *
      all_goals omega
    · intro k
      simp only [Term,one_mul,mul_zero,zero_add,best,le_refl,true_and]
      constructor
      · rintro ⟨u,le,rfl⟩
        rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;> simp
      · rintro (rfl|rfl)
        · exact ⟨1,le_rfl,by simp⟩
        · exact ⟨0,by decide,by simp⟩
  · refine ⟨m+s-1,0,0,⟨bound,by simpa using full,by simpa using full,?_,?_⟩,?_⟩
    · simp only [optimum,mul_zero,add_zero,zero_mul]
      omega
    · intro x y fit tight
      unfold optimum at tight
      simp only [mul_zero,zero_add,add_zero]
      rcases alternatives ab ht gap fit with (l|⟨rfl,rfl⟩)|(r|⟨rfl,rfl⟩) <;>
        try simp only [zero_mul,add_zero] at *
      all_goals omega
    · intro k
      simp [Term,best,gt.le,not_le.mpr gt]

/-- Boundary formula with the exact orientation counts at the optimum. -/
theorem classification (ha : 0<a) (ab : a<b) (ht : 2≤t) (hs : 2≤s) (m : ℕ)
    (lo : t*a≤W) (hi : W<t*a+(b-a)) (gap : t*(b-a)<b) (gap' : s*(b-a)<b) :
    (∀ n, RealPacks W (m*b+s*a) a b n ↔ n≤optimum m s t) ∧
    ∀ k l, k+l=optimum m s t →
      (RealSplit W (m*b+s*a) a b k l ↔ best s t k) := by
  have w := width ha ab ht lo hi gap.le
  obtain ⟨i,j,D,f,terms⟩ := face ab ht hs m gap gap'
  have wall_eq : wall (m*b+s*a) b a t (t-1) = optimum m s t := by
    apply le_antisymm ((wall_le_iff w.hb ha).mpr f.bound)
    exact f.value.symm.le.trans (((wall_le_iff w.hb ha).mp le_rfl) _ _ f.first)
  constructor
  · intro n
    rw [w.exact_count,wall_eq,one_mul]
  · intro k l e
    exact (w.classification f (e.trans (one_mul _).symm)).2.2.trans (terms k)

#print axioms width
#print axioms face
#print axioms classification
end PalletLoading.Support.Sampling.Progression.Boundary
