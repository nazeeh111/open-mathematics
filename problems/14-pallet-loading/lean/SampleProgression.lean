import SampleFace
import SampleLayers
import ThreeSquares

/-! On a width supported by the two pure profiles, all passing optimal
splits are realized by four grids. The split parameter runs through an
entire interval of integers, giving step pr in the horizontal count. -/

namespace PalletLoading.Support.Sampling.Progression

variable {W H a b g p r Z i j D k l t : ℕ}

/-- All intermediate integral profiles of the maximizing face fit. -/
theorem Face.profile (f : Face H a b p r Z i j D) (ht : t≤D) :
    (i+p*(D-t))*b+(j+r*t)*a≤H := by
  rcases le_total (r*a) (p*b) with x|x
  · have eq := congrArg (fun z => p*b*z) (Nat.sub_add_cancel ht)
    linarith only [f.first,eq,Nat.mul_le_mul_right t x]
  · have eq := congrArg (fun z => r*a*z) (Nat.sub_add_cancel ht)
    linarith only [f.last,eq,Nat.mul_le_mul_right (D-t) x]

private theorem column_sum (f : Face H a b p r Z i j D) (ht : t≤D) (m : ℕ) :
    m*p*(j+r*t)+m*r*(i+p*(D-t))=m*Z := by
  rw [← f.value]
  have eq := congrArg (fun z => m*p*r*z) (Nat.sub_add_cancel ht)
  linarith only [eq]

/-- Each strip needs room for p horizontal or r vertical tiles.
Several copies of the same strip merge into just two grids. -/
theorem Face.group (f : Face H a b p r Z i j D) (ht : t≤D) (m : ℕ) :
    GridPlan a b (m*max (p*b) (r*a)) H 2
      (m*p*(j+r*t)) (m*r*(i+p*(D-t))) := by
  let M := max (p*b) (r*a)
  have h : GridPlan a b (m*M) ((j+r*t)*a) 1 (m*p*(j+r*t)) 0 := by
    apply (GridPlan.grid (a:=a) (b:=b) false (m*p) (j+r*t)).pad _ le_rfl
    change m*p*b≤m*M
    rw [mul_assoc]
    exact Nat.mul_le_mul_left m (le_max_left _ _)
  have v : GridPlan a b (m*M) ((i+p*(D-t))*b) 1 0 (m*r*(i+p*(D-t))) := by
    apply (GridPlan.grid (a:=a) (b:=b) true (m*r) (i+p*(D-t))).pad _ le_rfl
    change m*r*a≤m*M
    rw [mul_assoc]
    exact Nat.mul_le_mul_left m (le_max_right _ _)
  have height := f.profile ht
  rw [add_comm] at height
  simpa only [add_zero,zero_add] using (h.above v).pad le_rfl height

/-- Divide the desired parameter by g. The remainder is the number
of strips using the next profile. When the remainder vanishes there
is no need for a profile past the last endpoint. -/
private theorem distribute (hg : 0<g) (ht : t≤g*D) :
    ∃ m n x y : ℕ, m+n=g ∧ x≤D ∧ y≤D ∧ m*x+n*y=t := by
  let x := t/g
  let n := t%g
  have eq : g*x+n=t := Nat.div_add_mod t g
  have le : x≤D := Nat.le_of_mul_le_mul_left (by omega : g*x≤g*D) hg
  by_cases zero : n=0
  · exact ⟨g,0,x,x,by omega,le,le,by simp only [zero_mul,add_zero]; omega⟩
  have pos : x+1≤D := by
    by_contra bad
    have same : x=D := by omega
    rw [same] at eq
    omega
  have size : n≤g := (Nat.mod_lt t hg).le
  refine ⟨g-n,n,x,x+1,Nat.sub_add_cancel size,le,pos,?_⟩
  rw [mul_add,mul_one,← add_assoc,← add_mul,Nat.sub_add_cancel size]
  exact eq

/-- Exact labels on the four grids, including when one group is empty. -/
theorem Width.four (w : Width W a b g p r) (f : Face H a b p r Z i j D)
    (total : k+l=g*Z) (count : Term g p r j D k) : GridPlan a b W H 4 k l := by
  obtain ⟨t,ht,kval⟩ := count
  obtain ⟨m,n,x,y,groups,hx,hy,dist⟩ := distribute w.hg ht
  let M := max (p*b) (r*a)
  have wide : m*M+n*M≤W := by
    rw [← add_mul,groups]
    unfold M
    rcases le_total (p*b) (r*a) with h|h
    · rw [max_eq_right h,← mul_assoc,← w.short]
      exact Nat.div_mul_le_self _ _
    · rw [max_eq_left h,← mul_assoc,← w.long]
      exact Nat.div_mul_le_self _ _
  have ks : m*p*(j+r*x)+n*p*(j+r*y)=k := by
    rw [kval,← groups,← dist]
    ring
  have both : m*Z+n*Z=g*Z := by rw [← add_mul,groups]
  have ls : m*r*(i+p*(D-x))+n*r*(i+p*(D-y))=l := by
    have first := column_sum f hx m
    have second := column_sum f hy n
    omega
  have layout := ((f.group hx m).beside (f.group hy n)).pad wide le_rfl
  rw [ks,ls] at layout
  exact layout

/-- At the optimal total, passing the two tables, membership in the
progression, realizability by four grids and unrestricted realizability
at the specified split are all equivalent. -/
theorem Width.classification (w : Width W a b g p r) (f : Face H a b p r Z i j D)
    (total : k+l=g*Z) :
    ((RealTable W H a b k l ∧ RealTable W H b a l k) ↔ Term g p r j D k) ∧
    (GridPlan a b W H 4 k l ↔ Term g p r j D k) ∧
    (RealSplit W H a b k l ↔ Term g p r j D k) := by
  have sound (x : RealSplit W H a b k l) := x.tables w.ha w.hb
  have term (h : RealTable W H a b k l ∧ RealTable W H b a l k) :=
    w.necessary f h.1 h.2 total
  have grid := w.four f total
  exact ⟨⟨term,fun t => sound (grid t).sound⟩,
    ⟨fun p => term (sound p.sound),grid⟩,⟨fun x => term (sound x),fun t => (grid t).sound⟩⟩

/-- The optimum itself, computed by one supporting-wall evaluation. -/
theorem Width.exact_count (w : Width W a b g p r) (H n : ℕ) :
    RealPacks W H a b n ↔ n≤g*wall H b a r p := by
  let Z := wall H b a r p
  obtain ⟨i,j,D,f⟩ := face_exists w.ha w.hb w.hp w.cop H
  constructor
  · intro pack
    obtain ⟨k,l,t,_,_,_,y⟩ := real_tables w.ha w.hb pack
    rw [← t]
    exact w.limit f y
  · intro h
    have t : g*p*j+g*r*(i+p*D)=g*Z := by unfold Z; rw [← f.value]; ring
    have grid := w.four f t ⟨0,Nat.zero_le _,by simp⟩
    exact Samples.restrict grid.sound.packs (h.trans_eq t.symm)

/-- Neither pure grid fills the width. There are three maximizing
profiles, hence five optimal orientation counts for two strips. -/
theorem example_43 :
    (∀ n, RealPacks 43 59 7 10 n ↔ n≤34) ∧
    (∀ k l : ℕ, k+l=34 →
      (RealSplit 43 59 7 10 k l ↔ k=4 ∨ k=10 ∨ k=16 ∨ k=22 ∨ k=28)) := by
  have w : Width 43 7 10 2 2 3 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    intro i j fit
    omega
  have f : Face 59 7 10 2 3 17 1 1 2 := by
    refine ⟨?_,by decide,by decide,by decide,?_⟩
    · intro i j h
      omega
    · intro i j h eq
      omega
  constructor
  · intro n
    rw [w.exact_count,show wall 59 10 7 3 2=17 by decide]
  · intro k l t
    rw [(w.classification f t).2.2,Term]
    constructor
    · rintro ⟨x,hx,e⟩
      omega
    · intro h
      exact ⟨(k-4)/6,by omega,by omega⟩

#print axioms Face.profile
#print axioms Face.group
#print axioms Width.four
#print axioms Width.classification
#print axioms Width.exact_count
#print axioms example_43
end PalletLoading.Support.Sampling.Progression
